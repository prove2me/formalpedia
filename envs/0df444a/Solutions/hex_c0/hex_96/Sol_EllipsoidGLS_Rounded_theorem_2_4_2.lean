-- Prove2me | solution 2 for EllipsoidGLS.Rounded.theorem_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:22.952318+00:00
-- url     : https://prove2.me/submissions/c0f1e87b-fc9f-446a-8857-87471a3e745d

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run
import Theorems.hex_0c.hex_72.Thm_EllipsoidGLS_Rounded_eq_32
import Theorems.hex_d4.hex_f2.Thm_EllipsoidGLS_Rounded_volume_ellipsoidBall

open Matrix EllipsoidGLS.Rounded

namespace T24Aux

lemma inv_smul_one {n : ℕ} (ρ : ℝ) (hρ : ρ ≠ 0) :
    (ρ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (ρ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (pow_ne_zero 2 hρ), one_smul]

lemma mem_ball_iff {n : ℕ} (z x : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    x ∈ LinearOptimization.ellipsoidBall z ρ ↔ (x - z) ⬝ᵥ (x - z) ≤ ρ ^ 2 := by
  unfold LinearOptimization.ellipsoidBall LinearOptimization.ellipsoid
  rw [inv_smul_one ρ hρ.ne', Set.mem_setOf_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]
  have h2 : 0 < ρ ^ 2 := by positivity
  rw [inv_mul_le_iff₀ h2, mul_one]

lemma dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma cs {n : ℕ} (c w : Fin n → ℝ) : |c ⬝ᵥ w| ≤ euclNorm c * euclNorm w := by
  unfold euclNorm
  rw [← Real.sqrt_mul (dot_self_nonneg c)]
  apply Real.abs_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c w
  unfold dotProduct
  simpa [sq] using this

lemma euclNorm_le_of_sq {n : ℕ} (w : Fin n → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) (h : w ⬝ᵥ w ≤ ρ ^ 2) :
    euclNorm w ≤ ρ := by
  unfold euclNorm
  exact Real.sqrt_le_iff.mpr ⟨hρ, h⟩

/-- `N ≥ 4n² log X` gives `exp(-N/(4n²)) ≤ rε/(2R²‖c‖)`. -/
lemma exp_bound {n : ℕ} (hn : 2 ≤ n) (R r ε : ℝ) (c : Fin n → ℝ) (hc : 1 ≤ euclNorm c)
    (hε : 0 < ε) (hεr : ε < r) (hrR : r ≤ R) :
    Real.exp (-(itN n R r ε c : ℝ) / (4 * (n : ℝ) ^ 2)) ≤ r * ε / (2 * R ^ 2 * euclNorm c) := by
  have hr : 0 < r := hε.trans hεr
  have hR : 0 < R := hr.trans_le hrR
  set X := 2 * R ^ 2 * euclNorm c / (r * ε) with hX
  have hXpos : 0 < X := by positivity
  have hn0 : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hN : Real.log X ≤ (itN n R r ε c : ℝ) / (4 * (n : ℝ) ^ 2) := by
    unfold itN
    rw [le_div_iff₀ hn0]
    push_cast
    have := Nat.le_ceil (Real.log X)
    nlinarith
  have : Real.exp (-(itN n R r ε c : ℝ) / (4 * (n : ℝ) ^ 2)) ≤ Real.exp (-Real.log X) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  calc _ ≤ Real.exp (-Real.log X) := this
    _ = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hXpos]
    _ = r * ε / (2 * R ^ 2 * euclNorm c) := by rw [hX, inv_div]

end T24Aux

open T24Aux in
theorem solution
    {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (a₀ c : Fin n → ℝ) (r R ε : ℝ)
    (hK : IsConvexBody K a₀ r R) (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r)
    (hR : 1 ≤ R)
    (hε1 : ε ≤ 1)
    (N : ℕ) (hN : N = itN n R r ε c)
    (x : ℕ → Fin n → ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (feas : ℕ → Prop)
    (a d : ℕ → Fin n → ℝ)
    (hrun : IsRoundedRun K c a₀ R (itDelta n N R) (itP N) N x A feas a d)
    (j : ℕ) (hj : j < N) (hfj : feas j)
    (hmax : ∀ k < N, feas k → c ⬝ᵥ x k ≤ c ⬝ᵥ x j) :
    ∀ y ∈ K, c ⬝ᵥ y - ε ≤ c ⬝ᵥ x j := by
  intro y hy
  obtain ⟨hconv, hcpt, hr, hrR, hballK, hKball⟩ := hK
  have hRpos : 0 < R := hr.trans_le hrR
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h32a, h32b, h32c⟩ := eq_32 hn K a₀ c r R ε ⟨hconv, hcpt, hr, hrR, hballK, hKball⟩ hc hε
    hεr hR hε1 N hN x A feas a d hrun
  set nc := euclNorm c with hnc
  set ζ := c ⬝ᵥ y with hζ
  set t := c ⬝ᵥ x j with ht
  by_contra hcon
  push Not at hcon
  -- y is within R of a₀
  have hyR : ζ - c ⬝ᵥ a₀ ≤ nc * R := by
    have h1 := (mem_ball_iff a₀ y R hRpos).mp (hKball hy)
    have h2 := euclNorm_le_of_sq (y - a₀) R hRpos.le h1
    have h3 := cs c (y - a₀)
    rw [dotProduct_sub] at h3
    have := (abs_le.mp h3).2
    have hnc0 : 0 ≤ nc := by linarith
    nlinarith
  set D := ζ - c ⬝ᵥ a₀ + r * nc with hD
  -- choice of λ
  obtain ⟨l, hl0, hl1, hlD, hlcase⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l * D ≤ ζ - t ∧
      (l = 1 ∨ (ζ - t < D ∧ l = (ζ - t) / D)) := by
    by_cases hDle : D ≤ ζ - t
    · exact ⟨1, one_pos, le_rfl, by linarith, Or.inl rfl⟩
    · push Not at hDle
      have hpos : 0 < ζ - t := by linarith
      have hDpos : 0 < D := by linarith
      refine ⟨(ζ - t) / D, div_pos hpos hDpos, (div_le_one hDpos).mpr hDle.le, ?_,
        Or.inr ⟨hDle, rfl⟩⟩
      rw [div_mul_cancel₀ _ hDpos.ne']
  -- the small ball inside K_N
  set p := y + l • (a₀ - y) with hp
  have hlr : 0 < l * r := mul_pos hl0 hr
  have hsub : LinearOptimization.ellipsoidBall p (l * r) ⊆ Kk K c x feas N := by
    intro z hz
    rw [mem_ball_iff p z (l * r) hlr] at hz
    set w := z - p with hw
    set u := a₀ + l⁻¹ • w with hu
    have hu_mem : u ∈ K := by
      apply hballK
      rw [mem_ball_iff a₀ u r hr]
      have : u - a₀ = l⁻¹ • w := by rw [hu]; abel
      rw [this, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hl2 : l⁻¹ * l⁻¹ * (w ⬝ᵥ w) ≤ l⁻¹ * l⁻¹ * (l * r) ^ 2 :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      calc _ ≤ l⁻¹ * l⁻¹ * (l * r) ^ 2 := hl2
        _ = r ^ 2 := by field_simp
    have hz_eq : z = (1 - l) • y + l • u := by
      rw [hu, smul_add, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul, hw, hp]
      module
    have hzK : z ∈ K := by
      rw [hz_eq]
      exact hconv hy hu_mem (by linarith) hl0.le (by ring)
    refine ⟨hzK, ?_⟩
    intro j' hj' hfj'
    have h1 := hmax j' hj' hfj'
    -- c ⬝ z ≥ t
    have hwn : euclNorm w ≤ l * r := euclNorm_le_of_sq w (l * r) hlr.le hz
    have hcw := (abs_le.mp (cs c w)).1
    have hz' : z = p + w := by rw [hw]; abel
    have hcz : c ⬝ᵥ z = ζ + l * (c ⬝ᵥ a₀ - ζ) + c ⬝ᵥ w := by
      rw [hz', hp, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    have hnc0 : 0 ≤ nc := by linarith
    have : nc * euclNorm w ≤ nc * (l * r) := mul_le_mul_of_nonneg_left hwn hnc0
    have : c ⬝ᵥ z ≥ ζ - l * D := by
      rw [hcz, hD]; nlinarith
    linarith
  -- volume comparison
  have hV := (volume_ellipsoidBall hn1 p (l * r) hlr)
  obtain ⟨hVpos, hVball⟩ := hV
  obtain ⟨-, hV0⟩ := volume_ellipsoidBall hn1 a₀ R hRpos
  have hchain : ENNReal.ofReal ((l * r) ^ n * unitBallVol n) ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) / (4 * (n : ℝ))) * (R ^ n * unitBallVol n)) := by
    rw [← hVball, ENNReal.ofReal_mul (Real.exp_pos _).le, ← h32c]
    exact (MeasureTheory.measure_mono hsub).trans (h32a.trans h32b)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
  have hpow : (l * r) ^ n ≤ (Real.exp (-(N : ℝ) / (4 * (n : ℝ) ^ 2)) * R) ^ n := by
    have hexp : Real.exp (-(N : ℝ) / (4 * (n : ℝ))) =
        Real.exp (-(N : ℝ) / (4 * (n : ℝ) ^ 2)) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [mul_pow (Real.exp _) R, ← hexp]
    have := hchain
    nlinarith [hVpos]
  have hlrle : l * r ≤ Real.exp (-(N : ℝ) / (4 * (n : ℝ) ^ 2)) * R :=
    (pow_le_pow_iff_left₀ hlr.le (by positivity) (by omega : n ≠ 0)).mp hpow
  have hE := exp_bound hn R r ε c hc hε hεr hrR
  rw [← hN] at hE
  have hl_small : l * r ≤ r * ε / (2 * R * nc) := by
    calc l * r ≤ Real.exp (-(N : ℝ) / (4 * (n : ℝ) ^ 2)) * R := hlrle
      _ ≤ r * ε / (2 * R ^ 2 * nc) * R := mul_le_mul_of_nonneg_right hE hRpos.le
      _ = r * ε / (2 * R * nc) := by field_simp
  have hncpos : 0 < nc := by linarith
  have hl_small' : l ≤ ε / (2 * R * nc) := by
    have h := hl_small
    rw [show r * ε / (2 * R * nc) = r * (ε / (2 * R * nc)) by ring] at h
    exact le_of_mul_le_mul_right (by linarith) hr
  have hhalf : ε / (2 * R * nc) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  rcases hlcase with h1 | ⟨hlt, hleq⟩
  · linarith
  · have hDpos : 0 < D := by linarith
    have hDle : D ≤ 2 * R * nc := by rw [hD]; nlinarith
    have : ζ - t = l * D := by rw [hleq, div_mul_cancel₀ _ hDpos.ne']
    have : l * D ≤ ε / (2 * R * nc) * (2 * R * nc) := by
      calc l * D ≤ l * (2 * R * nc) := mul_le_mul_of_nonneg_left hDle hl0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hl_small' (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
