-- Prove2me | solution 1 for SimpleOmega94.dual_fourier_mixing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:02:48.060038+00:00
-- url     : https://prove2.me/submissions/c6b459d1-2927-431d-be6e-e2818d34d964

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

set_option autoImplicit false

namespace SimpleOmega94.DualFourierMixing

private abbrev Vec (n : ℕ) := Fin n → ZMod 2

private lemma zmod2_add_eq_zero_scalar (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

private lemma zmod2_add_eq_zero {n : ℕ} (x y : Vec n) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    exact (zmod2_add_eq_zero_scalar (x i) (y i)).mp (congrFun h i)
  · rintro rfl
    funext i
    exact (zmod2_add_eq_zero_scalar (x i) (x i)).mpr rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private def zmod2Sign (t : ZMod 2) : ℝ :=
  if t = 0 then 1 else -1

private lemma zmod2Sign_zero : zmod2Sign 0 = 1 := by
  simp [zmod2Sign]

private lemma zmod2Sign_one : zmod2Sign 1 = -1 := by
  simp [zmod2Sign]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [zmod2Sign]
  · simp [zmod2Sign, h10]
  · simp [zmod2Sign, h10]
  · simp [zmod2Sign, h11, h10]

private def walsh {n : ℕ} (a x : Vec n) : ℝ :=
  zmod2Sign (dotProduct a x)

private lemma walsh_zero_left {n : ℕ} (x : Vec n) : walsh 0 x = 1 := by
  simp [walsh, zmod2Sign_zero]

private lemma walsh_add_right {n : ℕ} (a x y : Vec n) :
    walsh a (x + y) = walsh a x * walsh a y := by
  simp [walsh, dotProduct_add, zmod2Sign_add]

private lemma walsh_comm {n : ℕ} (a x : Vec n) : walsh a x = walsh x a := by
  simp [walsh, dotProduct_comm]

private lemma card_vec (n : ℕ) : Fintype.card (Vec n) = 2 ^ n := by
  simp [Vec, ZMod.card]

private lemma sum_walsh_eq {n : ℕ} (a : Vec n) :
    ∑ x : Vec n, walsh a x = if a = 0 then (2 ^ n : ℝ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [walsh_zero_left]
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have hai₀ : a i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
    let e : Vec n := Pi.single i₀ (1 : ZMod 2)
    have hdot : dotProduct a e = 1 := by
      simp [e, dotProduct, Pi.single_apply, hai₀]
    have hwe : walsh a e = -1 := by
      simp [walsh, hdot, zmod2Sign_one]
    have hshift :
        ∑ x : Vec n, walsh a x = ∑ x : Vec n, walsh a (x + e) := by
      exact (Equiv.sum_comp (Equiv.addRight e) (fun x => walsh a x)).symm
    have hneg : ∑ x : Vec n, walsh a (x + e) = - ∑ x : Vec n, walsh a x := by
      calc
        ∑ x : Vec n, walsh a (x + e)
            = ∑ x : Vec n, walsh a x * (-1) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [walsh_add_right, hwe]
        _ = - ∑ x : Vec n, walsh a x := by
              simp [Finset.sum_neg_distrib]
    linarith only [hshift, hneg]

private def gHat {μ : ℕ} (g : Vec μ → ℝ) (b : Vec μ) : ℝ :=
  ∑ x : Vec μ, g x * walsh b x

private lemma gHat_zero {μ : ℕ} (g : Vec μ → ℝ) :
    gHat g 0 = ∑ x : Vec μ, g x := by
  simp [gHat, walsh_zero_left]

private lemma parseval {μ : ℕ} (g : Vec μ → ℝ) :
    ∑ b : Vec μ, (gHat g b) ^ 2 = (2 ^ μ : ℝ) * ∑ x : Vec μ, (g x) ^ 2 := by
  have hexpand :
      ∑ b : Vec μ, (gHat g b) ^ 2 =
        ∑ x : Vec μ, ∑ y : Vec μ, g x * g y * ∑ b : Vec μ, walsh (x + y) b := by
    calc
      ∑ b : Vec μ, (gHat g b) ^ 2
          = ∑ b : Vec μ, ∑ x : Vec μ, ∑ y : Vec μ,
              g x * g y * walsh (x + y) b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [sq, gHat, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [walsh_comm (x + y) b, walsh_add_right]
            ring
      _ = ∑ x : Vec μ, ∑ y : Vec μ, ∑ b : Vec μ, g x * g y * walsh (x + y) b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Vec μ, ∑ y : Vec μ, g x * g y * ∑ b : Vec μ, walsh (x + y) b := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
  rw [hexpand]
  calc
    ∑ x : Vec μ, ∑ y : Vec μ, g x * g y * ∑ b : Vec μ, walsh (x + y) b
        = ∑ x : Vec μ, ∑ y : Vec μ,
            if y = x then g x * g y * (2 ^ μ : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [sum_walsh_eq, zmod2_add_eq_zero]
          by_cases hxy : y = x
          · subst hxy; simp
          · have hxy' : x ≠ y := Ne.symm hxy
            simp [hxy, hxy']
    _ = ∑ x : Vec μ, g x * g x * (2 ^ μ : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => by simp
    _ = (2 ^ μ : ℝ) * ∑ x : Vec μ, (g x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring

private lemma parseval_ne_zero {μ : ℕ} (g : Vec μ → ℝ) :
    ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0), (gHat g b) ^ 2 ≤
      (2 ^ μ : ℝ) * ∑ x : Vec μ, (g x) ^ 2 := by
  rw [← parseval g]
  exact Finset.sum_le_univ_sum_of_nonneg (fun b => sq_nonneg _)

/-- Transpose-inverse `Θ = (Mᵀ)⁻¹` of a linear automorphism `M` of `𝔽₂^μ`. -/
private noncomputable def dualEquiv {μ : ℕ} (M : Vec μ ≃ₗ[ZMod 2] Vec μ) :
    Vec μ ≃ₗ[ZMod 2] Vec μ :=
  let A : Matrix (Fin μ) (Fin μ) (ZMod 2) := LinearMap.toMatrix' M.toLinearMap
  let B : Matrix (Fin μ) (Fin μ) (ZMod 2) := LinearMap.toMatrix' M.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : M.toLinearMap * M.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : M.symm.toLinearMap * M.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  LinearEquiv.ofLinearMap (Matrix.toLin' B.transpose) (Matrix.toLin' A.transpose)
    (by rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, hAB, Matrix.transpose_one,
      Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, hBA, Matrix.transpose_one,
      Matrix.toLin'_one])

private lemma dotProduct_dualEquiv {μ : ℕ} (M : Vec μ ≃ₗ[ZMod 2] Vec μ) (b x : Vec μ) :
    dotProduct (M b) (dualEquiv M x) = dotProduct b x := by
  let A : Matrix (Fin μ) (Fin μ) (ZMod 2) := LinearMap.toMatrix' M.toLinearMap
  let B : Matrix (Fin μ) (Fin μ) (ZMod 2) := LinearMap.toMatrix' M.symm.toLinearMap
  have hMb : M b = A.mulVec b := by
    have h := congrArg (fun f => f b) (Matrix.toLin'_toMatrix' M.toLinearMap)
    exact h.symm
  have hDx : dualEquiv M x = B.transpose.mulVec x := rfl
  have hAtBt : A.transpose * B.transpose = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_one]
    have hBA : B * A = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      have hcomp : M.symm.toLinearMap * M.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hcomp, LinearMap.toMatrix'_id]
    rw [hBA]
  rw [hMb, hDx, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  have hvm : Matrix.vecMul (B.transpose.mulVec x) A =
      A.transpose.mulVec (B.transpose.mulVec x) :=
    (Matrix.mulVec_transpose A (B.transpose.mulVec x)).symm
  rw [hvm, Matrix.mulVec_mulVec, hAtBt, Matrix.one_mulVec, dotProduct_comm]

private lemma dualEquiv_injective {μ : ℕ} :
    Function.Injective (@dualEquiv μ) := by
  intro M₁ M₂ hEq
  ext b i
  have hdot : ∀ y : Vec μ, dotProduct (M₁ b) y = dotProduct (M₂ b) y := by
    intro y
    obtain ⟨x, rfl⟩ := (dualEquiv M₁).surjective y
    have h1 := dotProduct_dualEquiv M₁ b x
    have h2 := dotProduct_dualEquiv M₂ b x
    rw [← hEq] at h2
    exact h1.trans h2.symm
  have hi := hdot (Pi.single i (1 : ZMod 2))
  simpa [dotProduct, Pi.single_apply] using hi

private def projK {μ k : ℕ} (hk : k < μ) (y : Vec μ) : Vec k :=
  fun i => y ⟨i.1, Nat.lt_trans i.2 hk⟩

private def embedK {μ k : ℕ} (a : Vec k) : Vec μ :=
  fun i => if h : i.1 < k then a ⟨i.1, h⟩ else 0

private def inWperp {μ : ℕ} (k : ℕ) (a : Vec μ) : Prop :=
  ∀ i : Fin μ, k ≤ i.1 → a i = 0

private instance instDecidableInWperp {μ : ℕ} (k : ℕ) (a : Vec μ) :
    Decidable (inWperp k a) := by
  unfold inWperp
  infer_instance

private lemma dotProduct_embedK {μ k : ℕ} (hk : k < μ) (a : Vec k) (y : Vec μ) :
    dotProduct (embedK a) y = dotProduct a (projK hk y) := by
  unfold dotProduct embedK projK
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin μ)) (fun i => i.1 < k)]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin μ => ¬ i.1 < k),
        (if h : i.1 < k then a ⟨i.1, h⟩ else 0) * y i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hni : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
    simp [hni]
  rw [hzero, add_zero]
  refine Finset.sum_bij'
    (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun j _ => ⟨j.1, Nat.lt_trans j.2 hk⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro i _; ext; rfl
  · intro j _; ext; rfl
  · intro i hi
    have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
    simp [hlt]

private lemma sum_walsh_embedK {μ k : ℕ} (hk : k < μ) (y z : Vec μ) :
    ∑ a : Vec k, walsh (embedK a) (y + z) =
      if projK hk y = projK hk z then (2 ^ k : ℝ) else 0 := by
  have hrew :
      ∑ a : Vec k, walsh (embedK a) (y + z) =
        ∑ a : Vec k, walsh (projK hk y + projK hk z) a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [walsh, dotProduct_embedK hk a (y + z), walsh_comm, walsh]
    rfl
  rw [hrew]
  simp only [sum_walsh_eq, zmod2_add_eq_zero]

private lemma sum_coset_sq_eq {μ k : ℕ} (hk : k < μ)
    (M : Vec μ ≃ₗ[ZMod 2] Vec μ) (g : Vec μ → ℝ) :
    let Θ := dualEquiv M
    let S : Vec k → ℝ := fun c =>
      ∑ x ∈ Finset.univ.filter (fun x : Vec μ => projK hk (Θ x) = c), g x
    ∑ c : Vec k, (S c) ^ 2 =
      (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 +
        (2 ^ k : ℝ)⁻¹ *
          ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0 ∧ inWperp k (M b)),
            (gHat g b) ^ 2 := by
  intro Θ S
  have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
  -- Step 1: Rewrite ∑ c (S c)^2 as double sum over x, y with projK (Θ x) = projK (Θ y).
  have h1 :
      ∑ c : Vec k, (S c) ^ 2 =
        ∑ x : Vec μ, ∑ y : Vec μ,
          if projK hk (Θ x) = projK hk (Θ y) then g x * g y else 0 := by
    calc
      ∑ c : Vec k, (S c) ^ 2
          = ∑ c : Vec k, ∑ x : Vec μ, ∑ y : Vec μ,
              if projK hk (Θ x) = c ∧ projK hk (Θ y) = c then g x * g y else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [sq, Finset.sum_mul_sum]
            simp only [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : projK hk (Θ x) = c
            · simp only [hx, ↓reduceIte, true_and]
            · simp [hx]
      _ = ∑ x : Vec μ, ∑ y : Vec μ, ∑ c : Vec k,
              if projK hk (Θ x) = c ∧ projK hk (Θ y) = c then g x * g y else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Vec μ, ∑ y : Vec μ,
              if projK hk (Θ x) = projK hk (Θ y) then g x * g y else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases hxy : projK hk (Θ x) = projK hk (Θ y)
            · simp only [hxy, ↓reduceIte, and_self]
              rw [Finset.sum_ite_eq]
              simp
            · simp only [hxy, ↓reduceIte]
              refine Finset.sum_eq_zero fun c _ => ?_
              split_ifs with hc
              · exact absurd (hc.1.trans hc.2.symm) hxy
              · rfl
  -- Step 2: Insert character indicator `sum_walsh_embedK`.
  have h2 :
      ∑ c : Vec k, (S c) ^ 2 =
        (2 ^ k : ℝ)⁻¹ * ∑ a : Vec k, (gHat g (M.symm (embedK a))) ^ 2 := by
    rw [h1]
    have hinner :
        ∀ x y : Vec μ,
          (if projK hk (Θ x) = projK hk (Θ y) then g x * g y else 0) =
            (2 ^ k : ℝ)⁻¹ * (g x * g y * ∑ a : Vec k, walsh (embedK a) (Θ x + Θ y)) := by
      intro x y
      rw [sum_walsh_embedK hk (Θ x) (Θ y)]
      split_ifs
      · field_simp [h2k_ne]
      · simp
    calc
      ∑ x : Vec μ, ∑ y : Vec μ,
          (if projK hk (Θ x) = projK hk (Θ y) then g x * g y else 0)
          = ∑ x : Vec μ, ∑ y : Vec μ,
              (2 ^ k : ℝ)⁻¹ * ∑ a : Vec k, g x * g y * walsh (embedK a) (Θ x + Θ y) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [hinner x y, Finset.mul_sum]
      _ = (2 ^ k : ℝ)⁻¹ *
            ∑ x : Vec μ, ∑ y : Vec μ, ∑ a : Vec k,
              g x * g y * walsh (embedK a) (Θ x + Θ y) := by
            simp_rw [← Finset.mul_sum]
      _ = (2 ^ k : ℝ)⁻¹ *
            ∑ a : Vec k, ∑ x : Vec μ, ∑ y : Vec μ,
              g x * g y * walsh (embedK a) (Θ x + Θ y) := by
            congr 1
            calc
              ∑ x : Vec μ, ∑ y : Vec μ, ∑ a : Vec k, g x * g y * walsh (embedK a) (Θ x + Θ y)
                  = ∑ x : Vec μ, ∑ a : Vec k, ∑ y : Vec μ,
                      g x * g y * walsh (embedK a) (Θ x + Θ y) := by
                    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = ∑ a : Vec k, ∑ x : Vec μ, ∑ y : Vec μ,
                      g x * g y * walsh (embedK a) (Θ x + Θ y) := Finset.sum_comm
      _ = (2 ^ k : ℝ)⁻¹ * ∑ a : Vec k, (gHat g (M.symm (embedK a))) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [sq, gHat, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hwx : walsh (embedK a) (Θ x) = walsh (M.symm (embedK a)) x := by
              rw [walsh, walsh]
              congr 1
              have hd := dotProduct_dualEquiv M (M.symm (embedK a)) x
              simpa [Θ] using hd
            have hwy : walsh (embedK a) (Θ y) = walsh (M.symm (embedK a)) y := by
              rw [walsh, walsh]
              congr 1
              have hd := dotProduct_dualEquiv M (M.symm (embedK a)) y
              simpa [Θ] using hd
            rw [walsh_add_right, hwx, hwy]
            ring
  rw [h2]
  -- Step 3: Reindex `a : Vec k` to `b ∈ {b : Vec μ | inWperp k (M b)}`, then split `b = 0`.
  have h3 :
      ∑ a : Vec k, (gHat g (M.symm (embedK a))) ^ 2 =
        ∑ b ∈ Finset.univ.filter (fun b : Vec μ => inWperp k (M b)), (gHat g b) ^ 2 := by
    refine Finset.sum_bij'
      (fun a _ => M.symm (embedK a))
      (fun b _ => projK hk (M b))
      ?_ ?_ ?_ ?_ ?_
    · intro a _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [LinearEquiv.apply_symm_apply]
      intro i hi
      have hni : ¬ i.1 < k := not_lt.mpr hi
      simp [embedK, hni]
    · intro b _; exact Finset.mem_univ _
    · intro a _
      simp only [LinearEquiv.apply_symm_apply]
      funext i
      simp [projK, embedK, i.2]
    · intro b hb
      have hW : inWperp k (M b) := (Finset.mem_filter.mp hb).2
      apply M.injective
      simp only [LinearEquiv.apply_symm_apply]
      funext i
      by_cases hi : i.1 < k
      · simp [embedK, projK, hi]
      · simp [embedK, hi, hW i (not_lt.mp hi)]
    · intro a _; rfl
  rw [h3]
  have h0mem : (0 : Vec μ) ∈ Finset.univ.filter (fun b : Vec μ => inWperp k (M b)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [inWperp]
  have hsplit :
      ∑ b ∈ Finset.univ.filter (fun b : Vec μ => inWperp k (M b)), (gHat g b) ^ 2 =
        (gHat g 0) ^ 2 +
          ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0 ∧ inWperp k (M b)), (gHat g b) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ h0mem]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b
    simp
  rw [hsplit, gHat_zero, mul_add]

private lemma sum_coset_total {μ k : ℕ} (hk : k < μ)
    (Θ : Vec μ ≃ₗ[ZMod 2] Vec μ) (g : Vec μ → ℝ) :
    ∑ c : Vec k,
        (∑ x ∈ Finset.univ.filter (fun x : Vec μ => projK hk (Θ x) = c), g x) =
      ∑ x : Vec μ, g x :=
  Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Vec μ)))
    (t := (Finset.univ : Finset (Vec k)))
    (g := fun x => projK hk (Θ x))
    (f := g)
    (fun _ _ => Finset.mem_univ _)

private lemma Vk_and_Uk_eq {μ k : ℕ} (hk : k < μ)
    (M : Vec μ ≃ₗ[ZMod 2] Vec μ) (g : Vec μ → ℝ) :
    let Θ := dualEquiv M
    let S : Vec k → ℝ := fun c =>
      ∑ x ∈ Finset.univ.filter (fun x : Vec μ => projK hk (Θ x) = c), g x
    let Sbar : ℝ := (∑ x : Vec μ, g x) / (2 ^ k : ℝ)
    let Vk : ℝ := ∑ c : Vec k, (S c - Sbar) ^ 2
    let Uk : ℝ := (∑ c : Vec k, (S c) ^ 2) - ∑ x : Vec μ, (g x) ^ 2
    Vk = (2 ^ k : ℝ)⁻¹ *
          ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0 ∧ inWperp k (M b)),
            (gHat g b) ^ 2 ∧
    Uk = (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 + Vk - ∑ x : Vec μ, (g x) ^ 2 := by
  intro Θ S Sbar Vk Uk
  have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
  have htot : ∑ c : Vec k, S c = ∑ x : Vec μ, g x := sum_coset_total hk Θ g
  have hVk_expand : Vk = (∑ c : Vec k, (S c) ^ 2) - (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 := by
    have hcard : (Fintype.card (Vec k) : ℝ) = (2 ^ k : ℝ) := by
      exact_mod_cast card_vec k
    calc
      Vk = ∑ c : Vec k, ((S c) ^ 2 - 2 * Sbar * S c + Sbar ^ 2) := by
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = (∑ c : Vec k, (S c) ^ 2) - 2 * Sbar * (∑ c : Vec k, S c) +
            (Fintype.card (Vec k) : ℝ) * Sbar ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ c : Vec k, (S c) ^ 2) - (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 := by
            rw [htot, hcard]
            dsimp only [Sbar]
            field_simp [h2k_ne]
            ring
  have hsq := sum_coset_sq_eq hk M g
  constructor
  · rw [hVk_expand, hsq]
    ring
  · dsimp only [Uk]
    linarith only [hVk_expand]

/-- Abstract averaging lemma: if an injective family `M : ι → GL(𝔽₂^μ)` hits `W_k^⊥` with
frequency at most `B` on every nonzero `b`, then its dual family `H` satisfies both mixing
inequalities for every `g : 𝔽₂^μ → ℝ`. -/
private lemma mixing_of_hit_bound {μ k : ℕ} (hk : k < μ)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : ι → (Vec μ ≃ₗ[ZMod 2] Vec μ)) (hMinj : Function.Injective M)
    (B : ℝ)
    (hhit : ∀ b : Vec μ, b ≠ 0 →
      ((Finset.univ.filter (fun p : ι => inWperp k (M p b))).card : ℝ) /
        (Fintype.card ι : ℝ) ≤ B)
    (g : Vec μ → ℝ) :
    let H : Finset (Vec μ ≃ₗ[ZMod 2] Vec μ) :=
      Finset.univ.map ⟨fun p => dualEquiv (M p), dualEquiv_injective.comp hMinj⟩
    let S : (Vec μ ≃ₗ[ZMod 2] Vec μ) → Vec k → ℝ := fun Θ c =>
      ∑ x ∈ Finset.univ.filter (fun x : Vec μ => projK hk (Θ x) = c), g x
    let Sbar : ℝ := (∑ x : Vec μ, g x) / (2 ^ k : ℝ)
    let Vk : (Vec μ ≃ₗ[ZMod 2] Vec μ) → ℝ := fun Θ => ∑ c : Vec k, (S Θ c - Sbar) ^ 2
    let Uk : (Vec μ ≃ₗ[ZMod 2] Vec μ) → ℝ :=
      fun Θ => (∑ c : Vec k, (S Θ c) ^ 2) - ∑ x : Vec μ, (g x) ^ 2
    (∑ Θ ∈ H, Vk Θ) / (H.card : ℝ) ≤
      (2 ^ (μ - k) : ℝ) * B * ∑ x : Vec μ, (g x) ^ 2 ∧
    (∑ Θ ∈ H, Uk Θ) / (H.card : ℝ) ≤
      (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 +
        ((2 ^ (μ - k) : ℝ) * B - 1) * ∑ x : Vec μ, (g x) ^ 2 := by
  intro H S Sbar Vk Uk
  have hcardH : H.card = Fintype.card ι := by
    simp [H]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have h2k_ne : (2 ^ k : ℝ) ≠ 0 := ne_of_gt h2k_pos
  have hVk_avg :
      (∑ Θ ∈ H, Vk Θ) / (H.card : ℝ) ≤
        (2 ^ (μ - k) : ℝ) * B * ∑ x : Vec μ, (g x) ^ 2 := by
    rw [hcardH]
    have hsum :
        ∑ Θ ∈ H, Vk Θ =
          (2 ^ k : ℝ)⁻¹ *
            ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
              (gHat g b) ^ 2 *
                ((Finset.univ.filter (fun p : ι => inWperp k (M p b))).card : ℝ) := by
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      calc
        ∑ p : ι, Vk (dualEquiv (M p))
            = ∑ p : ι, (2 ^ k : ℝ)⁻¹ *
                ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0 ∧ inWperp k (M p b)),
                  (gHat g b) ^ 2 := by
              refine Finset.sum_congr rfl fun p _ => (Vk_and_Uk_eq hk (M p) g).1
        _ = (2 ^ k : ℝ)⁻¹ *
              ∑ p : ι, ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
                if inWperp k (M p b) then (gHat g b) ^ 2 else 0 := by
              rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext b
              simp
        _ = (2 ^ k : ℝ)⁻¹ *
              ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
                ∑ p : ι, if inWperp k (M p b) then (gHat g b) ^ 2 else 0 := by
              congr 1
              exact Finset.sum_comm
        _ = (2 ^ k : ℝ)⁻¹ *
              ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
                (gHat g b) ^ 2 *
                  ((Finset.univ.filter (fun p : ι => inWperp k (M p b))).card : ℝ) := by
              congr 1
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    have hdiv :
        ((2 ^ k : ℝ)⁻¹ *
            ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
              (gHat g b) ^ 2 *
                ((Finset.univ.filter (fun p : ι => inWperp k (M p b))).card : ℝ)) /
          (Fintype.card ι : ℝ) =
        (2 ^ k : ℝ)⁻¹ *
          ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
            (gHat g b) ^ 2 *
              (((Finset.univ.filter (fun p : ι => inWperp k (M p b))).card : ℝ) /
                (Fintype.card ι : ℝ)) := by
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun b _ => by rw [mul_div_assoc]
    rw [hdiv]
    have hle1 :
        ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
            (gHat g b) ^ 2 *
              (((Finset.univ.filter (fun p : ι => inWperp k (M p b))).card : ℝ) /
                (Fintype.card ι : ℝ)) ≤
        ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
            (gHat g b) ^ 2 * B := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb0 : b ≠ 0 := (Finset.mem_filter.mp hb).2
      exact mul_le_mul_of_nonneg_left (hhit b hb0) (sq_nonneg _)
    have hle2 :
        (2 ^ k : ℝ)⁻¹ *
            ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0), (gHat g b) ^ 2 * B ≤
          (2 ^ k : ℝ)⁻¹ * ((2 ^ μ : ℝ) * ∑ x : Vec μ, (g x) ^ 2) * B := by
      rw [← Finset.sum_mul, ← mul_assoc]
      have hB_nonneg : 0 ≤ B := by
        have hex : ∃ b : Vec μ, b ≠ 0 := by
          refine ⟨Pi.single ⟨0, by omega⟩ (1 : ZMod 2), ?_⟩
          intro h0
          have := congrFun h0 ⟨0, by omega⟩
          simp at this
        obtain ⟨b₀, hb₀⟩ := hex
        exact le_trans (by positivity) (hhit b₀ hb₀)
      refine mul_le_mul_of_nonneg_right ?_ hB_nonneg
      exact mul_le_mul_of_nonneg_left (parseval_ne_zero g) (by positivity)
    have hpow : (2 ^ k : ℝ)⁻¹ * (2 ^ μ : ℝ) = (2 ^ (μ - k) : ℝ) := by
      have hμk : μ = k + (μ - k) := (Nat.add_sub_of_le (le_of_lt hk)).symm
      conv_lhs => rw [hμk, pow_add]
      field_simp [h2k_ne]
    calc
      (2 ^ k : ℝ)⁻¹ *
          ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0),
            (gHat g b) ^ 2 *
              (((Finset.univ.filter (fun p : ι => inWperp k (M p b))).card : ℝ) /
                (Fintype.card ι : ℝ))
          ≤ (2 ^ k : ℝ)⁻¹ *
              ∑ b ∈ Finset.univ.filter (fun b : Vec μ => b ≠ 0), (gHat g b) ^ 2 * B :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ ≤ (2 ^ k : ℝ)⁻¹ * ((2 ^ μ : ℝ) * ∑ x : Vec μ, (g x) ^ 2) * B := hle2
      _ = (2 ^ (μ - k) : ℝ) * B * ∑ x : Vec μ, (g x) ^ 2 := by
            rw [← hpow]; ring
  refine ⟨hVk_avg, ?_⟩
  have hUk_sum :
      (∑ Θ ∈ H, Uk Θ) / (H.card : ℝ) =
        (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 +
          (∑ Θ ∈ H, Vk Θ) / (H.card : ℝ) - ∑ x : Vec μ, (g x) ^ 2 := by
    have hsumU :
        ∑ Θ ∈ H, Uk Θ =
          (H.card : ℝ) * ((2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 - ∑ x : Vec μ, (g x) ^ 2) +
            ∑ Θ ∈ H, Vk Θ := by
      have hpt :
          ∑ Θ ∈ H, Uk Θ =
            ∑ Θ ∈ H, (((2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 - ∑ x : Vec μ, (g x) ^ 2) +
              Vk Θ) := by
        rw [Finset.sum_map, Finset.sum_map]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hU : Uk (dualEquiv (M p)) =
            (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 + Vk (dualEquiv (M p)) -
              ∑ x : Vec μ, (g x) ^ 2 := (Vk_and_Uk_eq hk (M p) g).2
        simp only [Function.Embedding.coeFn_mk]
        linarith only [hU]
      rw [hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsumU, hcardH]
    field_simp [hcard_ne]
    ring
  rw [hUk_sum]
  linarith only [hVk_avg]

private lemma card_inWperp_nonzero (n d : ℕ) :
    (Finset.univ.filter (fun v : Vec n => v ≠ 0 ∧ inWperp (n - d) v)).card =
      2 ^ (n - d) - 1 := by
  have hcard_all :
      (Finset.univ.filter (fun v : Vec n => inWperp (n - d) v)).card = 2 ^ (n - d) := by
    have hle : n - d ≤ n := Nat.sub_le n d
    have hbij :
        (Finset.univ.filter (fun v : Vec n => inWperp (n - d) v)).card =
          (Finset.univ : Finset (Vec (n - d))).card := by
      refine Finset.card_bij
        (fun v _ => fun i : Fin (n - d) => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hW₁ := (Finset.mem_filter.mp hv₁).2
        have hW₂ := (Finset.mem_filter.mp hv₂).2
        funext i
        by_cases hi : i.1 < n - d
        · exact congrFun hEq ⟨i.1, hi⟩
        · rw [hW₁ i (not_lt.mp hi), hW₂ i (not_lt.mp hi)]
      · intro a _
        refine ⟨fun i => if h : i.1 < n - d then a ⟨i.1, h⟩ else 0, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro i hi
          have hni : ¬ i.1 < n - d := not_lt.mpr hi
          simp [hni]
        · funext i
          simp [i.2]
    rw [hbij, Finset.card_univ, card_vec]
  have h0mem : (0 : Vec n) ∈ Finset.univ.filter (fun v : Vec n => inWperp (n - d) v) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [inWperp]
  have herase :
      Finset.univ.filter (fun v : Vec n => v ≠ 0 ∧ inWperp (n - d) v) =
        (Finset.univ.filter (fun v : Vec n => inWperp (n - d) v)).erase 0 := by
    ext v
    simp [and_comm]
  rw [herase, Finset.card_erase_of_mem h0mem, hcard_all]

private lemma frac_sub_one_le (ρ' d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ ρ') :
    ((2 ^ (ρ' - d) - 1 : ℕ) : ℝ) / ((2 ^ ρ' - 1 : ℕ) : ℝ) ≤ (2 ^ d : ℝ)⁻¹ := by
  have h1 : 1 ≤ 2 ^ (ρ' - d) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 2 ^ ρ' := Nat.one_le_pow _ _ (by norm_num)
  have h2ρ'_gt1 : 1 < 2 ^ ρ' := by
    have : 1 ≤ ρ' := le_trans hd1 hd
    calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ρ' := Nat.pow_le_pow_right (by norm_num) this
  have hden_pos : (0 : ℝ) < ((2 ^ ρ' - 1 : ℕ) : ℝ) := by
    have : 0 < 2 ^ ρ' - 1 := by omega
    exact_mod_cast this
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ h2d_pos]
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  have hpow : (2 : ℝ) ^ (ρ' - d) * (2 : ℝ) ^ d = (2 : ℝ) ^ ρ' := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have h2d_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
    exact_mod_cast this
  nlinarith only [hpow, h2d_ge2]

/-- Case 1 (`ρ' = μ`): multiplication by nonzero elements of `GaloisField 2 μ`. -/
private lemma case_eq_proof (μ ρ : ℕ) (hμ : 1 ≤ μ) :
    let r : ℕ := 2 ^ ρ
    let Q : ℕ := 2 ^ μ
    ∃ H : Finset (Vec μ ≃ₗ[ZMod 2] Vec μ),
      H.Nonempty ∧
      H.card ≤ Q * (Q - 1) ∧
      ∀ (g : Vec μ → ℝ) (k : ℕ), μ - ρ ≤ k → ∀ (hk_hi : k < μ),
        let d : ℕ := μ - k
        let S : (Vec μ ≃ₗ[ZMod 2] Vec μ) → Vec k → ℝ :=
          fun Θ c => ∑ x ∈ Finset.univ.filter (fun x : Vec μ => projK hk_hi (Θ x) = c), g x
        let Sbar : ℝ := (∑ x : Vec μ, g x) / (2 ^ k : ℝ)
        let Vk : (Vec μ ≃ₗ[ZMod 2] Vec μ) → ℝ := fun Θ => ∑ c : Vec k, (S Θ c - Sbar) ^ 2
        let Uk : (Vec μ ≃ₗ[ZMod 2] Vec μ) → ℝ :=
          fun Θ => (∑ c : Vec k, (S Θ c) ^ 2) - ∑ x : Vec μ, (g x) ^ 2
        (∑ Θ ∈ H, Vk Θ) / (H.card : ℝ) ≤
          (1 + (2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Vec μ, (g x) ^ 2 ∧
        (∑ Θ ∈ H, Uk Θ) / (H.card : ℝ) ≤
          (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 +
            ((2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Vec μ, (g x) ^ 2 := by
  classical
  intro r Q
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 μ
  have hμ0 : μ ≠ 0 := by omega
  let eF : Vec μ ≃ₗ[ZMod 2] F :=
    LinearEquiv.ofFinrankEq (Vec μ) F (by rw [Module.finrank_fin_fun, GaloisField.finrank 2 hμ0])
  let : Fintype F := Fintype.ofEquiv (Vec μ) eF.toEquiv
  have hcardF : Fintype.card F = Q := by
    rw [Fintype.card_congr eF.toEquiv.symm, card_vec]
  let FUnits := {u : F // u ≠ 0}
  have : Nonempty FUnits := ⟨⟨1, one_ne_zero⟩⟩
  have hcardU : Fintype.card FUnits = Q - 1 := by
    have h := Fintype.card_subtype_compl (fun u : F => u = 0)
    simp only [FUnits, hcardF, Fintype.card_unique] at h ⊢
    exact h
  let mulEquiv : FUnits → (F ≃ₗ[ZMod 2] F) := fun u =>
    { toFun := fun x => u.1 * x
      invFun := fun x => u.1⁻¹ * x
      map_add' := mul_add u.1
      map_smul' := fun c x => by simp
      left_inv := fun x => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ u.2, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ u.2, one_mul] }
  let M : FUnits → (Vec μ ≃ₗ[ZMod 2] Vec μ) := fun u =>
    eF.trans ((mulEquiv u).trans eF.symm)
  have hMinj : Function.Injective M := by
    intro u₁ u₂ hEq
    have h1 := congrArg (fun f => eF (f (eF.symm 1))) hEq
    simp only [M, mulEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_one] at h1
    exact Subtype.ext h1
  let H : Finset (Vec μ ≃ₗ[ZMod 2] Vec μ) :=
    Finset.univ.map ⟨fun u => dualEquiv (M u), dualEquiv_injective.comp hMinj⟩
  have hHcard : H.card = Q - 1 := by
    simp [H, hcardU]
  have hQ_ge2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) hμ
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    have : H.card = 0 := by simp [hEmpty]
    omega
  · rw [hHcard]
    exact Nat.le_mul_of_pos_left (Q - 1) (by omega)
  · intro g k _ hk_hi
    dsimp only
    set d : ℕ := μ - k
    have hd1 : 1 ≤ d := by omega
    have hdμ : d ≤ μ := by omega
    have hμd : μ - d = k := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hhit : ∀ b : Vec μ, b ≠ 0 →
        ((Finset.univ.filter (fun u : FUnits => inWperp k (M u b))).card : ℝ) /
          (Fintype.card FUnits : ℝ) ≤ (2 ^ d : ℝ)⁻¹ + (2 * (r : ℝ))⁻¹ := by
      intro b hb
      have heb_ne : eF b ≠ 0 := by
        intro h0
        exact hb (eF.injective (by simpa using h0))
      have hcnt :
          (Finset.univ.filter (fun u : FUnits => inWperp k (M u b))).card =
            2 ^ (μ - d) - 1 := by
        rw [← card_inWperp_nonzero μ d]
        refine Finset.card_bij
          (fun u _ => M u b)
          ?_ ?_ ?_
        · intro u hu
          have hW := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro h0
            have : eF (M u b) = 0 := by simp [h0]
            simp only [M, mulEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
              LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_eq_zero] at this
            rcases this with hu0 | hb0
            · exact u.2 hu0
            · exact heb_ne hb0
          · rwa [hμd]
        · intro u₁ _ u₂ _ hEq
          have h1 := congrArg eF hEq
          simp only [M, mulEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
            LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h1
          exact Subtype.ext (mul_right_cancel₀ heb_ne h1)
        · intro v hv
          have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2.1
          have hvW : inWperp (μ - d) v := (Finset.mem_filter.mp hv).2.2
          have hev_ne : eF v ≠ 0 := fun h0 => hv0 (eF.injective (by simpa using h0))
          let u : FUnits := ⟨eF v * (eF b)⁻¹, mul_ne_zero hev_ne (inv_ne_zero heb_ne)⟩
          have hMeq : M u b = v := by
            apply eF.injective
            simp [M, mulEquiv, u, inv_mul_cancel_right₀ heb_ne]
          refine ⟨u, ?_, hMeq⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hMeq, ← hμd]
          exact hvW
      rw [hcnt, hcardU]
      have hfrac := frac_sub_one_le μ d hd1 hdμ
      have hnonneg : (0 : ℝ) ≤ (2 * (r : ℝ))⁻¹ := by positivity
      linarith only [hfrac, hnonneg]
    have hmix := mixing_of_hit_bound hk_hi M hMinj ((2 ^ d : ℝ)⁻¹ + (2 * (r : ℝ))⁻¹) hhit g
    have h2d_ne : (2 ^ d : ℝ) ≠ 0 := by positivity
    have hsimp1 : (2 ^ d : ℝ) * ((2 ^ d : ℝ)⁻¹ + (2 * (r : ℝ))⁻¹) =
        1 + (2 ^ d : ℝ) / (2 * (r : ℝ)) := by
      field_simp [h2d_ne, hr_pos.ne']
    have hsimp2 : (1 + (2 ^ d : ℝ) / (2 * (r : ℝ)) - 1) =
        (2 ^ d : ℝ) / (2 * (r : ℝ)) := by ring
    rw [hsimp1, hsimp2] at hmix
    exact hmix

/-- Case 2 (`ρ' < μ`): block polynomial family `M_{u, α}` over `GaloisField 2 ρ'`. -/
private lemma case_lt_proof (μ ρ ρ' : ℕ) (hμ : 1 ≤ μ) (hρ : ρ ≤ μ)
    (hρ'1 : 1 ≤ ρ') (hρ'lt : ρ' < μ) (hρρ' : ρ ≤ ρ') (hQge : 2 * μ * 2 ^ ρ ≤ 2 ^ ρ') :
    let r : ℕ := 2 ^ ρ
    let Q : ℕ := 2 ^ ρ'
    ∃ H : Finset (Vec μ ≃ₗ[ZMod 2] Vec μ),
      H.Nonempty ∧
      H.card ≤ Q * (Q - 1) ∧
      ∀ (g : Vec μ → ℝ) (k : ℕ), μ - ρ ≤ k → ∀ (hk_hi : k < μ),
        let d : ℕ := μ - k
        let S : (Vec μ ≃ₗ[ZMod 2] Vec μ) → Vec k → ℝ :=
          fun Θ c => ∑ x ∈ Finset.univ.filter (fun x : Vec μ => projK hk_hi (Θ x) = c), g x
        let Sbar : ℝ := (∑ x : Vec μ, g x) / (2 ^ k : ℝ)
        let Vk : (Vec μ ≃ₗ[ZMod 2] Vec μ) → ℝ := fun Θ => ∑ c : Vec k, (S Θ c - Sbar) ^ 2
        let Uk : (Vec μ ≃ₗ[ZMod 2] Vec μ) → ℝ :=
          fun Θ => (∑ c : Vec k, (S Θ c) ^ 2) - ∑ x : Vec μ, (g x) ^ 2
        (∑ Θ ∈ H, Vk Θ) / (H.card : ℝ) ≤
          (1 + (2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Vec μ, (g x) ^ 2 ∧
        (∑ Θ ∈ H, Uk Θ) / (H.card : ℝ) ≤
          (2 ^ k : ℝ)⁻¹ * (∑ x : Vec μ, g x) ^ 2 +
            ((2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Vec μ, (g x) ^ 2 := by
  classical
  intro r Q
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 ρ'
  have hρ'0 : ρ' ≠ 0 := by omega
  let eF : Vec ρ' ≃ₗ[ZMod 2] F :=
    LinearEquiv.ofFinrankEq (Vec ρ') F
      (by rw [Module.finrank_fin_fun, GaloisField.finrank 2 hρ'0])
  let : Fintype F := Fintype.ofEquiv (Vec ρ') eF.toEquiv
  have hcardF : Fintype.card F = Q := by
    rw [Fintype.card_congr eF.toEquiv.symm, card_vec]
  let FUnits := {u : F // u ≠ 0}
  have : Nonempty FUnits := ⟨⟨1, one_ne_zero⟩⟩
  have : Nonempty F := ⟨0⟩
  have hcardU : Fintype.card FUnits = Q - 1 := by
    have h := Fintype.card_subtype_compl (fun u : F => u = 0)
    simp only [FUnits, hcardF, Fintype.card_unique] at h ⊢
    exact h
  -- Number of high blocks `m = ⌈(μ - ρ') / ρ'⌉ = (μ - 1) / ρ'`.
  let m : ℕ := (μ - 1) / ρ'
  have hm_ge1 : 1 ≤ m := Nat.div_pos (by omega) (by omega)
  have hm_le_μ : m ≤ μ := le_trans (Nat.div_le_self _ _) (by omega)
  have hm_cover : μ - ρ' ≤ m * ρ' := by
    dsimp only [m]
    have hdiv := Nat.div_add_mod (μ - 1) ρ'
    have hmod : (μ - 1) % ρ' ≤ ρ' - 1 := by
      have := Nat.mod_lt (μ - 1) (by omega : 0 < ρ')
      omega
    have hmul : ρ' * ((μ - 1) / ρ') = ((μ - 1) / ρ') * ρ' := mul_comm _ _
    omega
  -- Linear projections onto `b_0` (last `ρ'` bits) and `b_1, ..., b_m` (first `μ - ρ'` bits).
  let block0 : Vec μ →ₗ[ZMod 2] F :=
    { toFun := fun b => eF (fun j : Fin ρ' => b ⟨μ - ρ' + j.1, by omega⟩)
      map_add' := fun b₁ b₂ => by
        rw [← map_add]; congr 1
      map_smul' := fun c b => by
        rw [← map_smul]; rfl }
  let blockHi : Fin m → (Vec μ →ₗ[ZMod 2] F) := fun t =>
    { toFun := fun b =>
        eF (fun j : Fin ρ' =>
          if h : t.1 * ρ' + j.1 < μ - ρ' then b ⟨t.1 * ρ' + j.1, by omega⟩ else 0)
      map_add' := fun b₁ b₂ => by
        rw [← map_add]; congr 1
        funext j
        by_cases h : t.1 * ρ' + j.1 < μ - ρ' <;> simp [h]
      map_smul' := fun c b => by
        rw [← map_smul]; congr 1
        funext j
        by_cases h : t.1 * ρ' + j.1 < μ - ρ' <;> simp [h] }
  let shift : F → (Vec μ →ₗ[ZMod 2] F) := fun α =>
    { toFun := fun b => ∑ t : Fin m, α ^ (t.1 + 1) * blockHi t b
      map_add' := fun b₁ b₂ => by
        simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c b => by
        simp only [map_smul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_smul_comm] }
  let assemble : Vec μ → F → Vec μ := fun b y i =>
    if h : i.1 < μ - ρ' then b i else eF.symm y ⟨i.1 - (μ - ρ'), by omega⟩
  have hblock0_assemble : ∀ b y, block0 (assemble b y) = y := by
    intro b y
    change eF (fun j : Fin ρ' => assemble b y ⟨μ - ρ' + j.1, by omega⟩) = y
    have hfun : (fun j : Fin ρ' => assemble b y ⟨μ - ρ' + j.1, by omega⟩) = eF.symm y := by
      funext j
      have hge : ¬ (μ - ρ' + j.1 < μ - ρ') := by omega
      simp only [assemble, hge, ↓reduceDIte]
      exact congrArg (eF.symm y) (Fin.ext (by dsimp; omega))
    rw [hfun, LinearEquiv.apply_symm_apply]
  have hshift_assemble : ∀ α b y, shift α (assemble b y) = shift α b := by
    intro α b y
    change ∑ t : Fin m, α ^ (t.1 + 1) * blockHi t (assemble b y) =
      ∑ t : Fin m, α ^ (t.1 + 1) * blockHi t b
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    change eF _ = eF _
    congr 1
    funext j
    by_cases hlt : t.1 * ρ' + j.1 < μ - ρ'
    · simp [assemble, hlt]
    · simp [hlt]
  let M : FUnits × F → (Vec μ ≃ₗ[ZMod 2] Vec μ) := fun ⟨u, α⟩ =>
    { toFun := fun b => assemble b (u.1 * (block0 b + shift α b))
      invFun := fun c => assemble c (u.1⁻¹ * block0 c - shift α c)
      map_add' := fun b₁ b₂ => by
        funext i
        by_cases hi : i.1 < μ - ρ'
        · simp [assemble, hi]
        · simp only [assemble, hi, ↓reduceDIte, Pi.add_apply, map_add, mul_add]
          ring
      map_smul' := fun c b => by
        funext i
        by_cases hi : i.1 < μ - ρ'
        · simp [assemble, hi]
        · simp only [assemble, hi, ↓reduceDIte, Pi.smul_apply, map_smul, RingHom.id_apply]
          have h1 : u.1 * (c • block0 b + c • shift α b) =
              c • (u.1 * (block0 b + shift α b)) := by
            rw [← smul_add, mul_smul_comm]
          rw [h1, map_smul, Pi.smul_apply]
      left_inv := fun b => by
        dsimp only
        rw [hblock0_assemble, hshift_assemble]
        have hval : u.1⁻¹ * (u.1 * (block0 b + shift α b)) - shift α b = block0 b := by
          rw [← mul_assoc, inv_mul_cancel₀ u.2, one_mul, add_sub_cancel_right]
        rw [hval]
        funext i
        by_cases hi : i.1 < μ - ρ'
        · simp [assemble, hi]
        · simp only [assemble, hi, ↓reduceDIte]
          change (eF.symm (eF (fun j : Fin ρ' => b ⟨μ - ρ' + j.1, by omega⟩)))
            ⟨i.1 - (μ - ρ'), by omega⟩ = b i
          rw [LinearEquiv.symm_apply_apply]
          exact congrArg b (Fin.ext (by dsimp; omega))
      right_inv := fun c => by
        dsimp only
        rw [hblock0_assemble, hshift_assemble]
        have hval : u.1 * (u.1⁻¹ * block0 c - shift α c + shift α c) = block0 c := by
          rw [sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ u.2, one_mul]
        rw [hval]
        funext i
        by_cases hi : i.1 < μ - ρ'
        · simp [assemble, hi]
        · simp only [assemble, hi, ↓reduceDIte]
          change (eF.symm (eF (fun j : Fin ρ' => c ⟨μ - ρ' + j.1, by omega⟩)))
            ⟨i.1 - (μ - ρ'), by omega⟩ = c i
          rw [LinearEquiv.symm_apply_apply]
          exact congrArg c (Fin.ext (by dsimp; omega)) }
  have hMinj : Function.Injective M := by
    intro ⟨u₁, α₁⟩ ⟨u₂, α₂⟩ hEq
    have hu : u₁ = u₂ := by
      let b₀ : Vec μ := assemble 0 1
      have h1 := congrArg (fun f => block0 (f b₀)) hEq
      have hM0 : ∀ (u : FUnits) (α : F), block0 (M (u, α) b₀) = u.1 := fun u α => by
        change block0 (assemble b₀ (u.1 * (block0 b₀ + shift α b₀))) = u.1
        rw [hblock0_assemble]
        have hs : shift α b₀ = 0 := by
          change shift α (assemble 0 1) = 0
          rw [hshift_assemble, map_zero]
        rw [hs, add_zero]
        have hb : block0 b₀ = 1 := hblock0_assemble 0 1
        rw [hb, mul_one]
      rw [hM0 u₁ α₁, hM0 u₂ α₂] at h1
      exact Subtype.ext h1
    subst hu
    have hα : α₁ = α₂ := by
      let e₀ : Vec μ := Pi.single ⟨0, by omega⟩ (1 : ZMod 2)
      have h1 := congrArg (fun f => block0 (f e₀)) hEq
      have hb0 : block0 e₀ = 0 := by
        change eF (fun j : Fin ρ' => e₀ ⟨μ - ρ' + j.1, by omega⟩) = 0
        have hzero : (fun j : Fin ρ' => e₀ ⟨μ - ρ' + j.1, by omega⟩) = 0 := by
          funext j
          have hne : (⟨μ - ρ' + j.1, by omega⟩ : Fin μ) ≠ ⟨0, by omega⟩ := by
            intro hc
            have := congrArg Fin.val hc
            dsimp at this; omega
          simp [e₀, Pi.single_eq_of_ne hne]
        rw [hzero, map_zero]
      have hhi : ∀ t : Fin m, blockHi t e₀ =
          if t.1 = 0 then eF (Pi.single ⟨0, by omega⟩ (1 : ZMod 2)) else 0 := by
        intro t
        by_cases ht : t.1 = 0
        · simp only [ht, ↓reduceIte]
          change eF _ = eF _
          congr 1
          funext j
          by_cases hj : j.1 = 0
          · have hlt : t.1 * ρ' + j.1 < μ - ρ' := by rw [ht, hj]; omega
            simp only [hlt, ↓reduceDIte]
            have hidx : (⟨t.1 * ρ' + j.1, by omega⟩ : Fin μ) = ⟨0, by omega⟩ := by
              ext; simp [ht, hj]
            have hj0 : j = ⟨0, by omega⟩ := by ext; exact hj
            rw [hidx, hj0]
            simp [e₀]
          · have hjne : j ≠ ⟨0, by omega⟩ := fun hc => hj (congrArg Fin.val hc)
            rw [Pi.single_eq_of_ne hjne]
            by_cases hlt : t.1 * ρ' + j.1 < μ - ρ'
            · simp only [hlt, ↓reduceDIte]
              have hne : (⟨t.1 * ρ' + j.1, by omega⟩ : Fin μ) ≠ ⟨0, by omega⟩ := by
                intro hc; have := congrArg Fin.val hc; dsimp at this; omega
              simp [e₀, Pi.single_eq_of_ne hne]
            · simp [hlt]
        · simp only [ht, ↓reduceIte]
          change eF _ = 0
          have hzero : (fun j : Fin ρ' =>
              if h : t.1 * ρ' + j.1 < μ - ρ' then e₀ ⟨t.1 * ρ' + j.1, by omega⟩ else 0) = 0 := by
            funext j
            by_cases hlt : t.1 * ρ' + j.1 < μ - ρ'
            · simp only [hlt, ↓reduceDIte]
              have hpos : 0 < t.1 * ρ' := Nat.mul_pos (by omega) (by omega)
              have hne : (⟨t.1 * ρ' + j.1, by omega⟩ : Fin μ) ≠ ⟨0, by omega⟩ := by
                intro hc; have := congrArg Fin.val hc; dsimp at this; omega
              simp [e₀, Pi.single_eq_of_ne hne]
            · simp [hlt]
          rw [hzero, map_zero]
      let v₀ : F := eF (Pi.single ⟨0, by omega⟩ (1 : ZMod 2))
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        simp [v₀] at h0
      have hsh : ∀ α : F, shift α e₀ = α * v₀ := fun α => by
        change ∑ t : Fin m, α ^ (t.1 + 1) * blockHi t e₀ = α * v₀
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
        · simp [hhi, v₀]
        · intro t _ htne
          have ht0 : t.1 ≠ 0 := fun hc => htne (Fin.ext hc)
          simp [hhi, ht0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hMe : ∀ α : F, block0 (M (u₁, α) e₀) = u₁.1 * (α * v₀) := fun α => by
        change block0 (assemble e₀ (u₁.1 * (block0 e₀ + shift α e₀))) = u₁.1 * (α * v₀)
        rw [hblock0_assemble, hb0, zero_add, hsh]
      rw [hMe α₁, hMe α₂] at h1
      exact mul_right_cancel₀ hv₀_ne (mul_left_cancel₀ u₁.2 h1)
    subst hα
    rfl
  let H : Finset (Vec μ ≃ₗ[ZMod 2] Vec μ) :=
    Finset.univ.map ⟨fun p => dualEquiv (M p), dualEquiv_injective.comp hMinj⟩
  have hHcard : H.card = (Q - 1) * Q := by
    simp [H, Fintype.card_prod, hcardU, hcardF]
  have hQ_ge2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ρ' := Nat.pow_le_pow_right (by norm_num) hρ'1
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    have : H.card = 0 := by simp [hEmpty]
    have : 0 < (Q - 1) * Q := Nat.mul_pos (by omega) (by omega)
    omega
  · rw [hHcard, mul_comm]
  · intro g k hk_lo hk_hi
    dsimp only
    set d : ℕ := μ - k
    have hd1 : 1 ≤ d := by omega
    have hdρ : d ≤ ρ := by omega
    have hdρ' : d ≤ ρ' := le_trans hdρ hρρ'
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hhit : ∀ b : Vec μ, b ≠ 0 →
        ((Finset.univ.filter (fun p : FUnits × F => inWperp k (M p b))).card : ℝ) /
          (Fintype.card (FUnits × F) : ℝ) ≤ (2 ^ d : ℝ)⁻¹ + (2 * (r : ℝ))⁻¹ := by
      intro b hb
      let P : Polynomial F :=
        Polynomial.C (block0 b) +
          ∑ t : Fin m, Polynomial.C (blockHi t b) * Polynomial.X ^ (t.1 + 1)
      have hPeval : ∀ α : F, P.eval α = block0 b + shift α b := by
        intro α
        simp only [P, shift, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, LinearMap.coe_mk,
          AddHom.coe_mk]
        congr 1
        refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      have hPdeg : P.natDegree ≤ m := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le m, fun t _ => ?_⟩
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
          omega
      have hPne : P ≠ 0 := by
        intro hP0
        have hb0_zero : block0 b = 0 := by
          have hc0 := congrArg (fun q : Polynomial F => q.coeff 0) hP0
          simp [P] at hc0
          exact hc0
        have hbhi_zero : ∀ t : Fin m, blockHi t b = 0 := by
          intro t
          have hct := congrArg (fun q : Polynomial F => q.coeff (t.1 + 1)) hP0
          simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
            zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hct
          rw [Finset.sum_eq_single t] at hct
          · simpa using hct
          · intro s _ hst
            have hne : t.1 ≠ s.1 := fun hc => hst (Fin.ext hc.symm)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ t) hmem
        apply hb
        funext i
        change b i = 0
        by_cases hi : i.1 < μ - ρ'
        · have ht_lt : i.1 / ρ' < m := by
            have h1 : i.1 < m * ρ' := lt_of_lt_of_le hi hm_cover
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
          have hj_lt : i.1 % ρ' < ρ' := Nat.mod_lt i.1 (by omega)
          let t : Fin m := ⟨i.1 / ρ', ht_lt⟩
          let j : Fin ρ' := ⟨i.1 % ρ', hj_lt⟩
          have hvec : (fun j' : Fin ρ' =>
              if h : t.1 * ρ' + j'.1 < μ - ρ' then b ⟨t.1 * ρ' + j'.1, by omega⟩ else 0) = 0 :=
            eF.injective (by simpa [blockHi] using hbhi_zero t)
          have hval := congrFun hvec j
          have heq : t.1 * ρ' + j.1 = i.1 := by
            dsimp only [t, j]
            rw [mul_comm]
            exact Nat.div_add_mod i.1 ρ'
          have hlt' : t.1 * ρ' + j.1 < μ - ρ' := by omega
          simp only [hlt', ↓reduceDIte, Pi.zero_apply] at hval
          have hidx : (⟨t.1 * ρ' + j.1, by omega⟩ : Fin μ) = i := Fin.ext heq
          rw [← hidx]
          exact hval
        · have hvec : (fun j : Fin ρ' => b ⟨μ - ρ' + j.1, by omega⟩) = 0 :=
            eF.injective (by simpa [block0] using hb0_zero)
          have hval := congrFun hvec ⟨i.1 - (μ - ρ'), by omega⟩
          simp only [Pi.zero_apply] at hval
          have hidx : (⟨μ - ρ' + (i.1 - (μ - ρ')), by omega⟩ : Fin μ) = i :=
            Fin.ext (by dsimp; omega)
          rw [← hidx]
          exact hval
      let Z : Finset F := Finset.univ.filter (fun α : F => P.eval α = 0)
      have hZ_card : Z.card ≤ m := by
        have hsub : Z ⊆ P.roots.toFinset := by
          intro α hα
          have hroot : P.IsRoot α := (Finset.mem_filter.mp hα).2
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
          exact hroot
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hPdeg))
      have hW_iff : ∀ (u : FUnits) (α : F),
          inWperp k (M (u, α) b) ↔ inWperp (ρ' - d) (eF.symm (u.1 * P.eval α)) := by
        intro u α
        rw [hPeval α]
        constructor
        · intro hW j hj
          have hi_lt : μ - ρ' + j.1 < μ := by omega
          have hi_ge : k ≤ μ - ρ' + j.1 := by omega
          have hMi := hW ⟨μ - ρ' + j.1, hi_lt⟩ hi_ge
          have hnotlt : ¬ (μ - ρ' + j.1 < μ - ρ') := by omega
          change assemble b (u.1 * (block0 b + shift α b)) ⟨μ - ρ' + j.1, hi_lt⟩ = 0 at hMi
          simp only [assemble, hnotlt, ↓reduceDIte] at hMi
          have hjidx : (⟨μ - ρ' + j.1 - (μ - ρ'), by omega⟩ : Fin ρ') = j :=
            Fin.ext (by dsimp; omega)
          rwa [hjidx] at hMi
        · intro hW i hi
          have hnotlt : ¬ (i.1 < μ - ρ') := by omega
          change assemble b (u.1 * (block0 b + shift α b)) i = 0
          simp only [assemble, hnotlt, ↓reduceDIte]
          have hge : ρ' - d ≤ i.1 - (μ - ρ') := by omega
          exact hW ⟨i.1 - (μ - ρ'), by omega⟩ hge
      have hcnt_le :
          (Finset.univ.filter (fun p : FUnits × F => inWperp k (M p b))).card ≤
            m * (Q - 1) + Q * (2 ^ (ρ' - d) - 1) := by
        have hfib' :
            (Finset.univ.filter (fun p : FUnits × F => inWperp k (M p b))).card =
              ∑ α : F, (Finset.univ.filter (fun u : FUnits => inWperp k (M (u, α) b))).card := by
          simp_rw [Finset.card_filter]
          rw [← Fintype.sum_prod_type_right']
        rw [hfib']
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset F) (fun α => P.eval α = 0)]
        have hpart1 :
            ∑ α ∈ Finset.univ.filter (fun α : F => P.eval α = 0),
                (Finset.univ.filter (fun u : FUnits => inWperp k (M (u, α) b))).card ≤
              m * (Q - 1) := by
          calc
            ∑ α ∈ Z, (Finset.univ.filter (fun u : FUnits => inWperp k (M (u, α) b))).card
                ≤ ∑ _α ∈ Z, (Q - 1) := by
                  refine Finset.sum_le_sum fun α _ => ?_
                  rw [← hcardU]
                  exact Finset.card_filter_le _ _
            _ = Z.card * (Q - 1) := by simp
            _ ≤ m * (Q - 1) := Nat.mul_le_mul_right _ hZ_card
        have hpart2 :
            ∑ α ∈ Finset.univ.filter (fun α : F => ¬ P.eval α = 0),
                (Finset.univ.filter (fun u : FUnits => inWperp k (M (u, α) b))).card ≤
              Q * (2 ^ (ρ' - d) - 1) := by
          have hterm : ∀ α : F, P.eval α ≠ 0 →
              (Finset.univ.filter (fun u : FUnits => inWperp k (M (u, α) b))).card =
                2 ^ (ρ' - d) - 1 := by
            intro α hPα
            rw [← card_inWperp_nonzero ρ' d]
            refine Finset.card_bij
              (fun u _ => eF.symm (u.1 * P.eval α)) ?_ ?_ ?_
            · intro u hu
              have hW := (hW_iff u α).mp (Finset.mem_filter.mp hu).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hW⟩
              intro h0
              have : u.1 * P.eval α = 0 := by
                have := congrArg eF h0
                simpa using this
              exact mul_ne_zero u.2 hPα this
            · intro u₁ _ u₂ _ hEq
              have h1 := congrArg eF hEq
              simp only [LinearEquiv.apply_symm_apply] at h1
              exact Subtype.ext (mul_right_cancel₀ hPα h1)
            · intro v hv
              have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2.1
              have hvW : inWperp (ρ' - d) v := (Finset.mem_filter.mp hv).2.2
              have hev_ne : eF v ≠ 0 := fun h0 => hv0 (eF.injective (by simpa using h0))
              let u : FUnits := ⟨eF v * (P.eval α)⁻¹, mul_ne_zero hev_ne (inv_ne_zero hPα)⟩
              have hu_val : eF.symm (u.1 * P.eval α) = v := by
                simp [u, inv_mul_cancel_right₀ hPα]
              refine ⟨u, ?_, hu_val⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hW_iff, hu_val]
              exact hvW
          calc
            ∑ α ∈ Finset.univ.filter (fun α : F => ¬ P.eval α = 0),
                (Finset.univ.filter (fun u : FUnits => inWperp k (M (u, α) b))).card
                = ∑ _α ∈ Finset.univ.filter (fun α : F => ¬ P.eval α = 0),
                    (2 ^ (ρ' - d) - 1) := by
                  refine Finset.sum_congr rfl fun α hα => hterm α (Finset.mem_filter.mp hα).2
            _ = (Finset.univ.filter (fun α : F => ¬ P.eval α = 0)).card * (2 ^ (ρ' - d) - 1) := by
                  simp
            _ ≤ Q * (2 ^ (ρ' - d) - 1) := by
                  refine Nat.mul_le_mul_right _ ?_
                  rw [← hcardF]
                  exact Finset.card_filter_le _ _
        exact add_le_add hpart1 hpart2
      have hcardProd : Fintype.card (FUnits × F) = (Q - 1) * Q := by
        rw [Fintype.card_prod, hcardU, hcardF]
      rw [hcardProd]
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
      have hQm1_pos : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) := by
        have : 0 < Q - 1 := by omega
        exact_mod_cast this
      have hcnt_leR :
          ((Finset.univ.filter (fun p : FUnits × F => inWperp k (M p b))).card : ℝ) ≤
            (m : ℝ) * ((Q - 1 : ℕ) : ℝ) + (Q : ℝ) * ((2 ^ (ρ' - d) - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcnt_le
      have hdiv_le :
          ((Finset.univ.filter (fun p : FUnits × F => inWperp k (M p b))).card : ℝ) /
            (((Q - 1) * Q : ℕ) : ℝ) ≤
          (m : ℝ) / (Q : ℝ) + ((2 ^ (ρ' - d) - 1 : ℕ) : ℝ) / ((Q - 1 : ℕ) : ℝ) := by
        have hden_pos : (0 : ℝ) < (((Q - 1) * Q : ℕ) : ℝ) := by
          push_cast; positivity
        rw [div_le_iff₀ hden_pos]
        calc
          ((Finset.univ.filter (fun p : FUnits × F => inWperp k (M p b))).card : ℝ)
              ≤ (m : ℝ) * ((Q - 1 : ℕ) : ℝ) + (Q : ℝ) * ((2 ^ (ρ' - d) - 1 : ℕ) : ℝ) := hcnt_leR
          _ = ((m : ℝ) / (Q : ℝ) + ((2 ^ (ρ' - d) - 1 : ℕ) : ℝ) / ((Q - 1 : ℕ) : ℝ)) *
                (((Q - 1) * Q : ℕ) : ℝ) := by
                push_cast
                field_simp [hQ_pos.ne', hQm1_pos.ne']
      have hmQ : (m : ℝ) / (Q : ℝ) ≤ (2 * (r : ℝ))⁻¹ := by
        rw [div_le_iff₀ hQ_pos]
        have hmR : (m : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hm_le_μ
        have hQgeR : (2 : ℝ) * (μ : ℝ) * (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQge
        have h1 : (2 * (r : ℝ))⁻¹ * (2 * (μ : ℝ) * (r : ℝ)) = (μ : ℝ) := by
          field_simp [hr_pos.ne']
        have h2 : (2 * (r : ℝ))⁻¹ * (2 * (μ : ℝ) * (r : ℝ)) ≤ (2 * (r : ℝ))⁻¹ * (Q : ℝ) :=
          mul_le_mul_of_nonneg_left hQgeR (by positivity)
        linarith only [hmR, h1, h2]
      have hfrac := frac_sub_one_le ρ' d hd1 hdρ'
      linarith only [hdiv_le, hmQ, hfrac]
    have hmix := mixing_of_hit_bound hk_hi M hMinj ((2 ^ d : ℝ)⁻¹ + (2 * (r : ℝ))⁻¹) hhit g
    have h2d_ne : (2 ^ d : ℝ) ≠ 0 := by positivity
    have hsimp1 : (2 ^ d : ℝ) * ((2 ^ d : ℝ)⁻¹ + (2 * (r : ℝ))⁻¹) =
        1 + (2 ^ d : ℝ) / (2 * (r : ℝ)) := by
      field_simp [h2d_ne, hr_pos.ne']
    have hsimp2 : (1 + (2 ^ d : ℝ) / (2 * (r : ℝ)) - 1) =
        (2 ^ d : ℝ) / (2 * (r : ℝ)) := by ring
    rw [hsimp1, hsimp2] at hmix
    exact hmix

private lemma dual_fourier_mixing_proof (μ ρ : ℕ) (hμ : 1 ≤ μ) (hρ : ρ ≤ μ) :
    let r : ℕ := 2 ^ ρ
    let ρ' : ℕ := min μ (Nat.clog 2 (2 * μ * r))
    let Q : ℕ := 2 ^ ρ'
    ∃ H : Finset ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)),
      H.Nonempty ∧
      H.card ≤ Q * (Q - 1) ∧
      H.card ≤ 16 * μ ^ 2 * r ^ 2 ∧
      ∀ (g : (Fin μ → ZMod 2) → ℝ) (k : ℕ), μ - ρ ≤ k → ∀ (hk_hi : k < μ),
        let d : ℕ := μ - k
        let S : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → (Fin k → ZMod 2) → ℝ :=
          fun Θ c =>
            ∑ x ∈ Finset.univ.filter (fun x : Fin μ → ZMod 2 =>
              (fun i : Fin k => Θ x ⟨i.1, Nat.lt_trans i.2 hk_hi⟩) = c), g x
        let Sbar : ℝ := (∑ x : Fin μ → ZMod 2, g x) / (2 ^ k : ℝ)
        let Vk : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → ℝ :=
          fun Θ => ∑ c : Fin k → ZMod 2, (S Θ c - Sbar) ^ 2
        let Uk : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → ℝ :=
          fun Θ => (∑ c : Fin k → ZMod 2, (S Θ c) ^ 2) - ∑ x : Fin μ → ZMod 2, (g x) ^ 2
        (∑ Θ ∈ H, Vk Θ) / (H.card : ℝ) ≤
          (1 + (2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin μ → ZMod 2, (g x) ^ 2 ∧
        (∑ Θ ∈ H, Uk Θ) / (H.card : ℝ) ≤
          (2 ^ k : ℝ)⁻¹ * (∑ x : Fin μ → ZMod 2, g x) ^ 2 +
            ((2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin μ → ZMod 2, (g x) ^ 2 := by
  intro r ρ' Q
  have hr_ge1 : 1 ≤ r := Nat.one_le_pow _ _ (by norm_num)
  have h2μr_ge2 : 2 ≤ 2 * μ * r := by
    have h1 : 1 ≤ μ * r := Nat.mul_pos (by omega) (by omega)
    have h2 : 2 * μ * r = 2 * (μ * r) := by ring
    omega
  have hclog_ge1 : 1 ≤ Nat.clog 2 (2 * μ * r) := by
    by_contra h0
    have hc0 : Nat.clog 2 (2 * μ * r) = 0 := by omega
    have hle : 2 * μ * r ≤ 2 ^ 0 := by
      rw [← hc0]
      exact Nat.le_pow_clog (by norm_num) (2 * μ * r)
    omega
  have hρ'1 : 1 ≤ ρ' := le_min hμ hclog_ge1
  have hρ'le_μ : ρ' ≤ μ := min_le_left _ _
  have hρρ' : ρ ≤ ρ' := by
    refine le_min hρ ?_
    by_contra hlt
    push Not at hlt
    have hpow1 : 2 * μ * r ≤ 2 ^ Nat.clog 2 (2 * μ * r) :=
      Nat.le_pow_clog (by norm_num) (2 * μ * r)
    have hpow2 : 2 ^ Nat.clog 2 (2 * μ * r) ≤ 2 ^ ρ :=
      Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)
    have hle : 2 * μ * r ≤ r := le_trans hpow1 hpow2
    have hge : 2 * r ≤ 2 * μ * r := by
      nlinarith only [hμ, hr_ge1]
    omega
  have hQ_le : Q ≤ 4 * μ * r := by
    let c := Nat.clog 2 (2 * μ * r)
    have hc1 : 1 ≤ c := hclog_ge1
    have hpow_lt : 2 ^ (c - 1) < 2 * μ * r := by
      have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < 2 * μ * r)
      simpa [c] using this
    have h2c : 2 ^ c = 2 * 2 ^ (c - 1) := by
      have h1 : c = (c - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      ring
    have hQ_le_c : Q ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
    have h4 : 4 * μ * r = 2 * (2 * μ * r) := by ring
    omega
  have hQ16 : Q * (Q - 1) ≤ 16 * μ ^ 2 * r ^ 2 := by
    have h1 : Q * (Q - 1) ≤ Q * Q := Nat.mul_le_mul_left Q (Nat.sub_le Q 1)
    have h2 : Q * Q ≤ (4 * μ * r) * (4 * μ * r) := Nat.mul_le_mul hQ_le hQ_le
    have h3 : (4 * μ * r) * (4 * μ * r) = 16 * μ ^ 2 * r ^ 2 := by ring
    omega
  by_cases hμeq : ρ' = μ
  · obtain ⟨H, hne, hcard, hmix⟩ := case_eq_proof μ ρ hμ
    have hQeq : Q = 2 ^ μ := by simp [Q, hμeq]
    refine ⟨H, hne, by rwa [hQeq], le_trans (by rwa [hQeq]) hQ16, hmix⟩
  · have hρ'lt : ρ' < μ := lt_of_le_of_ne hρ'le_μ hμeq
    have hρ'eq : ρ' = Nat.clog 2 (2 * μ * r) := by
      dsimp only [ρ'] at hρ'lt ⊢
      exact min_eq_right (by omega)
    have hQge : 2 * μ * 2 ^ ρ ≤ 2 ^ ρ' := by
      rw [hρ'eq]
      exact Nat.le_pow_clog (by norm_num) (2 * μ * 2 ^ ρ)
    obtain ⟨H, hne, hcard, hmix⟩ :=
      case_lt_proof μ ρ ρ' hμ hρ hρ'1 hρ'lt hρρ' hQge
    exact ⟨H, hne, hcard, le_trans hcard hQ16, hmix⟩

end SimpleOmega94.DualFourierMixing

theorem solution (μ ρ : ℕ) (hμ : 1 ≤ μ) (hρ : ρ ≤ μ) :
    let r : ℕ := 2 ^ ρ
    let ρ' : ℕ := min μ (Nat.clog 2 (2 * μ * r))
    let Q : ℕ := 2 ^ ρ'
    ∃ H : Finset ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)),
      H.Nonempty ∧
      H.card ≤ Q * (Q - 1) ∧
      H.card ≤ 16 * μ ^ 2 * r ^ 2 ∧
      ∀ (g : (Fin μ → ZMod 2) → ℝ) (k : ℕ), μ - ρ ≤ k → ∀ (hk_hi : k < μ),
        let d : ℕ := μ - k
        let S : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → (Fin k → ZMod 2) → ℝ :=
          fun Θ c =>
            ∑ x ∈ Finset.univ.filter (fun x : Fin μ → ZMod 2 =>
              (fun i : Fin k => Θ x ⟨i.1, Nat.lt_trans i.2 hk_hi⟩) = c), g x
        let Sbar : ℝ := (∑ x : Fin μ → ZMod 2, g x) / (2 ^ k : ℝ)
        let Vk : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → ℝ :=
          fun Θ => ∑ c : Fin k → ZMod 2, (S Θ c - Sbar) ^ 2
        let Uk : ((Fin μ → ZMod 2) ≃ₗ[ZMod 2] (Fin μ → ZMod 2)) → ℝ :=
          fun Θ => (∑ c : Fin k → ZMod 2, (S Θ c) ^ 2) - ∑ x : Fin μ → ZMod 2, (g x) ^ 2
        (∑ Θ ∈ H, Vk Θ) / (H.card : ℝ) ≤
          (1 + (2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin μ → ZMod 2, (g x) ^ 2 ∧
        (∑ Θ ∈ H, Uk Θ) / (H.card : ℝ) ≤
          (2 ^ k : ℝ)⁻¹ * (∑ x : Fin μ → ZMod 2, g x) ^ 2 +
            ((2 ^ d : ℝ) / (2 * (r : ℝ))) * ∑ x : Fin μ → ZMod 2, (g x) ^ 2 :=
  SimpleOmega94.DualFourierMixing.dual_fourier_mixing_proof μ ρ hμ hρ
