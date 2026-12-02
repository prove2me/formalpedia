-- Prove2me | solution 1 for DiscIsoCurvature.Cube.example_3_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:55:45.205899+00:00
-- url     : https://prove2.me/submissions/5d95f265-df0f-404d-9182-eb4a2a025cdd

import Mathlib
import Definitions.hex_c8.hex_62.Def_DiscIsoCurvature_Cube_Basic
import Definitions.hex_aa.hex_87.Def_DiscIsoCurvature_Cube_Semigroup
import Definitions.hex_57.hex_e2.Def_DiscIsoCurvature_Cube_Curvature
import Definitions.hex_25.hex_3f.Def_DiscIsoCurvature_Cube_Influence

section
namespace DiscIsoCurvature.Cube.Dev.Common

theorem flip_flip {n : ℕ} (x : BoolCube n) (i : Fin n) : flip (flip x i) i = x := by
  unfold flip
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem flip_bijective {n : ℕ} (i : Fin n) : Function.Bijective (fun x : BoolCube n => flip x i) :=
  Function.Involutive.bijective (fun x => flip_flip x i)

theorem wStar_pos {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (x : BoolCube n) :
    0 < wStar μ i x := by
  unfold wStar
  exact Real.sqrt_pos.2 (div_pos (hμ _) (hμ _))

theorem delta_eq {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (g : BoolCube n → ℝ)
    (x : BoolCube n) :
    delta (wStar μ) (qStar μ) i g x = wStar μ i x / 2 * (g (flip x i) - g x) := by
  unfold delta
  have : (1 / 2) * wStar μ i x * qStar μ i x = (wStar μ i x / 2) ^ 2 := by
    have : qStar μ i x = wStar μ i x / 2 := by unfold qStar wStar; ring
    rw [this]; ring
  rw [this, Real.sqrt_sq (div_pos (wStar_pos μ hμ i x) two_pos).le]

theorem qStar_eq {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    qStar μ i x = wStar μ i x / 2 := by unfold qStar wStar; ring

end DiscIsoCurvature.Cube.Dev.Common
end

section
namespace DiscIsoCurvature.Cube.Dev.E39
open Common

noncomputable def ind {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) : ℝ :=
  if f (flip x i) ≠ f x then 1 else 0

theorem ind_flip {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    ind f i (flip x i) = ind f i x := by
  unfold ind
  rw [Common.flip_flip]
  by_cases h : f (flip x i) = f x
  · simp [h]
  · simp [h, Ne.symm h]

theorem ind_nonneg {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) : 0 ≤ ind f i x := by
  unfold ind; split_ifs <;> norm_num

theorem sq_diff {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n)
    (x : BoolCube n) : (f (flip x i) - f x) ^ 2 = 4 * ind f i x := by
  unfold ind
  rcases hf x with h | h <;> rcases hf (flip x i) with h' | h' <;> simp [h, h'] <;> norm_num

theorem abs_diff {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n)
    (x : BoolCube n) : |f (flip x i) - f x| = 2 * ind f i x := by
  unfold ind
  rcases hf x with h | h <;> rcases hf (flip x i) with h' | h' <;> simp [h, h'] <;> norm_num

theorem w_sq {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (x : BoolCube n) :
    wStar μ i x ^ 2 = μ (flip x i) / μ x := by
  unfold wStar
  rw [Real.sq_sqrt (div_pos (hμ _) (hμ _)).le]

theorem gammaI_eq {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n) (x : BoolCube n) :
    gammaI (wStar μ) (qStar μ) i f f x = μ (flip x i) / μ x * ind f i x := by
  unfold gammaI
  rw [qStar_eq, ← w_sq μ hμ]
  have := sq_diff f hf i x
  nlinarith [this]

theorem absDelta_eq {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n) (x : BoolCube n) :
    absDelta (wStar μ) (qStar μ) i f x = wStar μ i x * ind f i x := by
  unfold absDelta
  rw [delta_eq μ hμ, abs_mul, abs_diff f hf, abs_of_pos (div_pos (wStar_pos μ hμ i x) two_pos)]
  ring

theorem sens_eq {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) :
    sensitivity f x = ∑ i, ind f i x := by
  unfold sensitivity ind; rfl

theorem expect_ind_w {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (f : BoolCube n → ℝ)
    (i : Fin n) :
    expect μ (fun x => μ (flip x i) / μ x * ind f i x) = influence μ f i := by
  unfold expect influence
  have h1 : ∀ x, μ x * (μ (flip x i) / μ x * ind f i x) = μ (flip x i) * ind f i (flip x i) := by
    intro x
    rw [ind_flip]; have := (hμ x).ne'; field_simp
  simp only [h1]
  have := (flip_bijective (n := n) i).sum_comp (fun y => μ y * ind f i y)
  rw [this]
  rfl

end DiscIsoCurvature.Cube.Dev.E39
end

section
namespace DiscIsoCurvature.Cube.Dev.E39

theorem expect_mono {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (h1 h2 : BoolCube n → ℝ)
    (h : ∀ x, h1 x ≤ h2 x) : expect μ h1 ≤ expect μ h2 := by
  unfold expect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x).le

theorem expect_smul {n : ℕ} (μ : BoolCube n → ℝ) (c : ℝ) (h : BoolCube n → ℝ) :
    expect μ (fun x => c * h x) = c * expect μ h := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem sqrt_bounds {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (f : BoolCube n → ℝ)
    (b : ℝ) (hb0 : 0 < b)
    (hb : ∀ i x, b ≤ Real.sqrt (μ (flip x i) / μ x) ∧ Real.sqrt (μ (flip x i) / μ x) ≤ 1 / b)
    (x : BoolCube n) :
    b * Real.sqrt (sensitivity f x) ≤
        Real.sqrt (∑ i, μ (flip x i) / μ x * (if f (flip x i) ≠ f x then 1 else 0)) ∧
      Real.sqrt (∑ i, μ (flip x i) / μ x * (if f (flip x i) ≠ f x then 1 else 0)) ≤
        (1 / b) * Real.sqrt (sensitivity f x) := by
  have hs : sensitivity f x = ∑ i, ind f i x := sens_eq f x
  have hsum : ∑ i, μ (flip x i) / μ x * (if f (flip x i) ≠ f x then 1 else 0)
      = ∑ i, wStar μ i x ^ 2 * ind f i x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w_sq μ hμ]; rfl
  rw [hsum, hs]
  have hlo : ∀ i, b ^ 2 * ind f i x ≤ wStar μ i x ^ 2 * ind f i x := fun i =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0.le (hb i x).1 2) (ind_nonneg f i x)
  have hhi : ∀ i, wStar μ i x ^ 2 * ind f i x ≤ (1 / b) ^ 2 * ind f i x := fun i =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Common.wStar_pos μ hμ i x).le (hb i x).2 2)
      (ind_nonneg f i x)
  have h1 : b ^ 2 * ∑ i, ind f i x ≤ ∑ i, wStar μ i x ^ 2 * ind f i x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hlo i
  have h2 : ∑ i, wStar μ i x ^ 2 * ind f i x ≤ (1 / b) ^ 2 * ∑ i, ind f i x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hhi i
  have hnn : 0 ≤ ∑ i, ind f i x := Finset.sum_nonneg fun i _ => ind_nonneg f i x
  constructor
  · calc b * Real.sqrt (∑ i, ind f i x) = Real.sqrt (b ^ 2 * ∑ i, ind f i x) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb0.le]
      _ ≤ _ := Real.sqrt_le_sqrt h1
  · calc _ ≤ Real.sqrt ((1 / b) ^ 2 * ∑ i, ind f i x) := Real.sqrt_le_sqrt h2
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end DiscIsoCurvature.Cube.Dev.E39
end

section
namespace DiscIsoCurvature.Cube

theorem chk_example_3_9 {n : ℕ} (μ : BoolCube n → ℝ) (hμ : IsFullDist μ) (f : BoolCube n → ℝ)
    (hf : IsBoolean f) :
    ((∀ i, wInfluenceI μ (wStar μ) (qStar μ) i f = influence μ f i) ∧
      wInfluence μ (wStar μ) (qStar μ) f = ∑ i, wInfluenceI μ (wStar μ) (qStar μ) i f) ∧
    (wSurfaceArea μ (wStar μ) (qStar μ) f =
        expect μ (fun x => Real.sqrt
          (∑ i, μ (flip x i) / μ x * (if f (flip x i) ≠ f x then 1 else 0))) ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 →
        (∀ i x, b ≤ Real.sqrt (μ (flip x i) / μ x) ∧ Real.sqrt (μ (flip x i) / μ x) ≤ 1 / b) →
        b * wSurfaceArea μ (wStar μ) (qStar μ) f ≤ surfaceArea μ f ∧
          surfaceArea μ f ≤ (1 / b) * wSurfaceArea μ (wStar μ) (qStar μ) f) ∧
    (wSqInfluence μ (wStar μ) (qStar μ) f =
        ∑ i, (expect μ (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0))) ^ 2 ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 →
        (∀ i x, b ≤ Real.sqrt (μ (flip x i) / μ x) ∧ Real.sqrt (μ (flip x i) / μ x) ≤ 1 / b) →
        b ^ 2 * wSqInfluence μ (wStar μ) (qStar μ) f ≤ sqInfluence μ f ∧
          sqInfluence μ f ≤ (1 / b ^ 2) * wSqInfluence μ (wStar μ) (qStar μ) f) := by
  have hμ' : ∀ x, 0 < μ x := hμ.1
  have hf' : ∀ x, f x = 1 ∨ f x = -1 := hf
  have P1 : ∀ i, wInfluenceI μ (wStar μ) (qStar μ) i f = influence μ f i := by
    intro i
    unfold wInfluenceI
    have : (fun x => gammaI (wStar μ) (qStar μ) i f f x) =
        fun x => μ (flip x i) / μ x * Dev.E39.ind f i x :=
      funext fun x => Dev.E39.gammaI_eq μ hμ' f hf' i x
    rw [this]
    exact Dev.E39.expect_ind_w μ hμ' f i
  have hgam : ∀ x, gamma (wStar μ) (qStar μ) f f x =
      ∑ i, μ (flip x i) / μ x * (if f (flip x i) ≠ f x then 1 else 0) := fun x =>
    Finset.sum_congr rfl fun i _ => Dev.E39.gammaI_eq μ hμ' f hf' i x
  have P3 : wSurfaceArea μ (wStar μ) (qStar μ) f =
      expect μ (fun x => Real.sqrt
        (∑ i, μ (flip x i) / μ x * (if f (flip x i) ≠ f x then 1 else 0))) := by
    unfold wSurfaceArea
    simp only [hgam]
  have hexp_ind : ∀ i, expect μ (fun x => Dev.E39.ind f i x) = influence μ f i := fun i => rfl
  have hSA : ∀ b : ℝ, 0 < b → (∀ i x, b ≤ Real.sqrt (μ (flip x i) / μ x) ∧
      Real.sqrt (μ (flip x i) / μ x) ≤ 1 / b) →
      b * surfaceArea μ f ≤ wSurfaceArea μ (wStar μ) (qStar μ) f ∧
        wSurfaceArea μ (wStar μ) (qStar μ) f ≤ (1 / b) * surfaceArea μ f := by
    intro b hb0 hb
    rw [P3]; unfold surfaceArea
    constructor
    · have := Dev.E39.expect_mono μ hμ'
        (fun x => b * Real.sqrt (sensitivity f x))
        (fun x => Real.sqrt (∑ i, μ (flip x i) / μ x * (if f (flip x i) ≠ f x then 1 else 0)))
        (fun x => (Dev.E39.sqrt_bounds μ hμ' f b hb0 hb x).1)
      rwa [Dev.E39.expect_smul] at this
    · have := Dev.E39.expect_mono μ hμ'
        (fun x => Real.sqrt (∑ i, μ (flip x i) / μ x * (if f (flip x i) ≠ f x then 1 else 0)))
        (fun x => (1 / b) * Real.sqrt (sensitivity f x))
        (fun x => (Dev.E39.sqrt_bounds μ hμ' f b hb0 hb x).2)
      rwa [Dev.E39.expect_smul] at this
  have P5 : wSqInfluence μ (wStar μ) (qStar μ) f =
      ∑ i, (expect μ (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0))) ^ 2 := by
    unfold wSqInfluence
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    congr 1
    funext x
    rw [Dev.E39.absDelta_eq μ hμ' f hf' i x]; rfl
  have hE : ∀ b : ℝ, 0 < b → (∀ i x, b ≤ Real.sqrt (μ (flip x i) / μ x) ∧
      Real.sqrt (μ (flip x i) / μ x) ≤ 1 / b) → ∀ i,
      b * influence μ f i ≤ expect μ (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0)) ∧
        expect μ (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0)) ≤ (1 / b) * influence μ f i := by
    intro b hb0 hb i
    constructor
    · have := Dev.E39.expect_mono μ hμ' (fun x => b * Dev.E39.ind f i x)
        (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0))
        (fun x => mul_le_mul_of_nonneg_right (hb i x).1 (Dev.E39.ind_nonneg f i x))
      rwa [Dev.E39.expect_smul] at this
    · have := Dev.E39.expect_mono μ hμ'
        (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0))
        (fun x => (1 / b) * Dev.E39.ind f i x)
        (fun x => mul_le_mul_of_nonneg_right (hb i x).2 (Dev.E39.ind_nonneg f i x))
      rwa [Dev.E39.expect_smul] at this
  have hInf0 : ∀ i, 0 ≤ influence μ f i := fun i =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ' x).le (Dev.E39.ind_nonneg f i x)
  refine ⟨⟨P1, ?_⟩, ⟨P3, ?_⟩, ⟨P5, ?_⟩⟩
  · unfold wInfluence wInfluenceI gamma expect
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  · intro b hb0 hb1 hb
    obtain ⟨h1, h2⟩ := hSA b hb0 hb
    constructor
    · calc b * wSurfaceArea μ (wStar μ) (qStar μ) f ≤ b * ((1 / b) * surfaceArea μ f) :=
            mul_le_mul_of_nonneg_left h2 hb0.le
        _ = surfaceArea μ f := by field_simp
    · calc surfaceArea μ f = (1 / b) * (b * surfaceArea μ f) := by field_simp
        _ ≤ (1 / b) * wSurfaceArea μ (wStar μ) (qStar μ) f :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  · intro b hb0 hb1 hb
    rw [P5]
    have hlo : ∀ i, b ^ 2 * influence μ f i ^ 2 ≤ (expect μ (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0))) ^ 2 := fun i => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hb0.le (hInf0 i)) (hE b hb0 hb i).1 2
    have hhi : ∀ i, (expect μ (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0))) ^ 2 ≤ (1 / b) ^ 2 * influence μ f i ^ 2 := fun i => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ ?_ (hE b hb0 hb i).2 2
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ' x).le
        (mul_nonneg (Real.sqrt_nonneg _) (Dev.E39.ind_nonneg f i x))
    have h1 : b ^ 2 * sqInfluence μ f ≤ ∑ i, (expect μ (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0))) ^ 2 := by
      unfold sqInfluence; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hlo i
    have h2 : ∑ i, (expect μ (fun x => Real.sqrt (μ (flip x i) / μ x) *
          (if f (flip x i) ≠ f x then 1 else 0))) ^ 2 ≤ (1 / b) ^ 2 * sqInfluence μ f := by
      unfold sqInfluence; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hhi i
    have hb2 : 0 < b ^ 2 := by positivity
    constructor
    · calc _ ≤ b ^ 2 * ((1 / b) ^ 2 * sqInfluence μ f) := mul_le_mul_of_nonneg_left h2 hb2.le
        _ = sqInfluence μ f := by field_simp
    · calc sqInfluence μ f = (1 / b ^ 2) * (b ^ 2 * sqInfluence μ f) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end DiscIsoCurvature.Cube
end

theorem solution : type_of% @DiscIsoCurvature.Cube.chk_example_3_9 := @DiscIsoCurvature.Cube.chk_example_3_9
