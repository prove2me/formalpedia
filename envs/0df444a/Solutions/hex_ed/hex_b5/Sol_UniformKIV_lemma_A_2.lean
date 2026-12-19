-- Prove2me | solution 1 for UniformKIV.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:55.924728+00:00
-- url     : https://prove2.me/submissions/3a45718b-f1ca-4410-af80-a6b5c631d89d

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace Matrix
open MeasureTheory UniformKIV ContinuousLinearMap

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma ridge_unit {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    IsUnit (A + r • 1) := by
  let L := A + r • (1 : E →L[ℝ] E)
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp L
  have hc : IsCoercive B := by
    refine ⟨r, hr, fun x => ?_⟩
    change r * ‖x‖ * ‖x‖ ≤ ⟪A x + r • x, x⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [ha.inner_nonneg_left x]
  have eq : (⇑L) = ⇑hc.continuousLinearEquivOfBilin := by
    funext x
    exact ext_inner_right ℝ fun y => (hc.continuousLinearEquivOfBilin_apply x y).symm
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  change Function.Bijective L
  rw [eq]
  exact hc.continuousLinearEquivOfBilin.bijective

private lemma inverse_apply {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  change (A * Ring.inverse A) x = x
  rw [Ring.mul_inverse_cancel _ hu, ContinuousLinearMap.one_apply]

private lemma ridge_positive {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    (Ring.inverse (A + r • 1)).IsPositive := by
  let B := A + r • (1 : E →L[ℝ] E)
  let R := Ring.inverse B
  have hb : B.IsPositive := ha.add (isPositive_one.smul_of_nonneg hr.le)
  have he : ∀ x, B (R x) = x := inverse_apply (ridge_unit ha hr)
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    have e : ⟪B (R x), R y⟫_ℝ = ⟪R x, B (R y)⟫_ℝ := hb.isSymmetric _ _
    rw [he, he] at e
    exact e.symm
  · intro x
    have e := hb.inner_nonneg_right (R x)
    rw [he] at e
    exact e

private lemma unique_min {A : E →L[ℝ] F} {R : F →L[ℝ] F} (hr : R.IsPositive)
    {r : ℝ} (h : 0 < r) (b : F) (x : E) :
    IsMinOn (fun y => ⟪b - A y, R (b - A y)⟫_ℝ + r * ‖y‖ ^ 2) Set.univ x ↔
      x = Ring.inverse ((adjoint A ∘L R ∘L A) + r • (1 : E →L[ℝ] E)) (adjoint A (R b)) := by
  let L := (adjoint A ∘L R ∘L A) + r • (1 : E →L[ℝ] E)
  let a := Ring.inverse L (adjoint A (R b))
  let f := fun y : E => ⟪b - A y, R (b - A y)⟫_ℝ + r * ‖y‖ ^ 2
  have ha : adjoint A (R (A a)) + r • a = adjoint A (R b) :=
    inverse_apply (ridge_unit (hr.adjoint_conj A) h) _
  have cross (y : E) : ⟪A y, R (b - A a)⟫_ℝ = r * ⟪y, a⟫_ℝ := by
    rw [map_sub, inner_sub_right, ← adjoint_inner_right, ← adjoint_inner_right, ← ha,
      inner_add_right, real_inner_smul_right]
    ring
  have expand (y : E) : f (a + y) = f a + ⟪A y, R (A y)⟫_ℝ + r * ‖y‖ ^ 2 := by
    have sym : ⟪b - A a, R (A y)⟫_ℝ = ⟪A y, R (b - A a)⟫_ℝ := by
      rw [real_inner_comm]
      exact hr.isSymmetric _ _
    dsimp only [f]
    rw [map_add, ← sub_sub, map_sub R (b - A a), inner_sub_left, inner_sub_right,
      inner_sub_right, sym, cross, ← real_inner_self_eq_norm_sq (a + y), inner_add_left,
      inner_add_right, inner_add_right, real_inner_comm a y, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  change IsMinOn f Set.univ x ↔ x = a
  rw [isMinOn_univ_iff]
  constructor
  · intro hx
    have he := expand (x - a)
    rw [add_sub_cancel] at he
    by_contra hne
    have hp := mul_pos h (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
    linarith [hr.inner_nonneg_right (A (x - a)), hx a]
  · intro hx y
    have he := expand (y - a)
    rw [add_sub_cancel] at he
    rw [hx]
    linarith [hr.inner_nonneg_right (A (y - a)), mul_nonneg h.le (sq_nonneg ‖y - a‖)]

variable {n : ℕ}

private noncomputable def synth (f : Fin n → E) : (Fin n → ℝ) →ₗ[ℝ] E where
  toFun v := ∑ i, v i • f i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

private lemma synth_inner (f : Fin n → E) (v : Fin n → ℝ) (x : E) :
    ⟪x, synth f v⟫_ℝ = (fun i => ⟪x, f i⟫_ℝ) ⬝ᵥ v := by
  change ⟪x, ∑ i, v i • f i⟫_ℝ = _
  rw [inner_sum]
  simp only [real_inner_smul_right, dotProduct, mul_comm]

private lemma dual_solve (hn : 0 < n) {A : E →L[ℝ] E} (ha : A.IsPositive)
    {r : ℝ} (hr : 0 < r) (f : Fin n → E) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u v, synth f u = synth f v → Q *ᵥ u = Q *ᵥ v)
    (hA : ∀ v, A (synth f v) = (n : ℝ)⁻¹ • synth f (Q *ᵥ v)) (v : Fin n → ℝ) :
    Ring.inverse (A + r • 1) ((n : ℝ)⁻¹ • synth f v) =
      synth f ((Q + ((n : ℝ) * r) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ v) := by
  let B := Q + ((n : ℝ) * r) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let L := A + r • (1 : E →L[ℝ] E)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hl : Function.Injective L := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (ridge_unit ha hr)).1
  have intertwine (u : Fin n → ℝ) : L (synth f u) = (n : ℝ)⁻¹ • synth f (B *ᵥ u) := by
    change A (synth f u) + r • synth f u = _
    rw [hA, show B = _ from rfl, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      map_add, map_smul, smul_add, smul_smul, inv_mul_cancel_left₀ hn']
  have hb : IsUnit B := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v huv
    have hs : synth f u = synth f v := hl (by rw [intertwine, intertwine, huv])
    unfold B at huv
    rw [Matrix.add_mulVec, Matrix.add_mulVec, hQ u v hs, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at huv
    exact (smul_right_inj (mul_ne_zero hn' hr.ne')).mp (add_left_cancel huv)
  apply hl
  rw [inverse_apply (ridge_unit ha hr), intertwine, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hb), Matrix.one_mulVec]

end Operators

section Sample

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {n : ℕ} (D : Fin n → 𝒵 × 𝒳 × ℝ)

private lemma sz_pos : (SzHat M n D).IsPositive := by
  apply IsPositive.smul_of_nonneg _ (by positivity)
  apply isPositive_sum
  intro i _
  let z := M.ϕ (D i).1
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    change ⟪⟪z, x⟫_ℝ • z, y⟫_ℝ = ⟪x, ⟪z, y⟫_ℝ • z⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm x z, mul_comm]
  · intro x
    change 0 ≤ ⟪⟪z, x⟫_ℝ • z, x⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_self_nonneg _

private lemma sh_apply (x : Hx) : SHat M n D x =
    (n : ℝ)⁻¹ • synth (fun i => M.ϕ (D i).1) (fun i => ⟪M.ψ (D i).2.1, x⟫_ℝ) := by
  rw [SHat, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  rfl

private lemma star_apply (z : Hz) : SHatStar M n D z =
    (n : ℝ)⁻¹ • synth (fun i => M.ψ (D i).2.1) (fun i => ⟪M.ϕ (D i).1, z⟫_ℝ) := by
  apply ext_inner_right ℝ
  intro x
  rw [SHatStar, adjoint_inner_left, sh_apply, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm x, synth_inner, synth_inner]
  simp only [dotProduct, real_inner_comm, mul_comm]

private lemma rz_values (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ) (v : Fin n → ℝ) :
    (fun i => ⟪M.ϕ (D i).1, RzHat M n D μ
      ((n : ℝ)⁻¹ • synth (fun j => M.ϕ (D j).1) v)⟫_ℝ) = Kmat M n D μ *ᵥ v := by
  let Z := fun i => M.ϕ (D i).1
  have gram (u : Fin n → ℝ) : KZZ M n D *ᵥ u = fun i => ⟪Z i, synth Z u⟫_ℝ := by
    funext i
    rw [synth_inner]
    rfl
  have ha (u : Fin n → ℝ) : SzHat M n D (synth Z u) =
      (n : ℝ)⁻¹ • synth Z (KZZ M n D *ᵥ u) := by
    rw [gram, SzHat, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    rfl
  have he := dual_solve hn (sz_pos M D) hμ Z (KZZ M n D)
    (fun u w hw => by rw [gram, gram, hw]) ha v
  change (fun i => ⟪Z i, Ring.inverse (SzHat M n D + μ • 1) ((n : ℝ)⁻¹ • synth Z v)⟫_ℝ) = _
  rw [he, Kmat, ← Matrix.mulVec_mulVec, gram]

private lemma tx_solve (hn : 0 < n) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (v : Fin n → ℝ) :
    TmlHatInv M n D μ lam ((n : ℝ)⁻¹ • synth (fun i => M.ψ (D i).2.1) v) =
      synth (fun i => M.ψ (D i).2.1)
        ((Kmat M n D μ * KXX M n D + ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ v) := by
  let X := fun i => M.ψ (D i).2.1
  have gram (u : Fin n → ℝ) : KXX M n D *ᵥ u = fun i => ⟪X i, synth X u⟫_ℝ := by
    funext i
    rw [synth_inner]
    rfl
  have ht : (TmuHat M n D μ).IsPositive :=
    (ridge_positive (sz_pos M D) hμ).adjoint_conj (SHat M n D)
  apply dual_solve hn ht hlam
  · intro u w hw
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gram, gram, hw]
  · intro u
    change SHatStar M n D (RzHat M n D μ (SHat M n D (synth X u))) = _
    rw [sh_apply, star_apply, rz_values M D hn hμ, ← Matrix.mulVec_mulVec, gram]

end Sample

theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (hn : 0 < n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    (∀ h : Hx, IsMinOn (empObj M n D μ lam) Set.univ h ↔ h = hHat M n D μ lam) ∧
      ∀ x : 𝒳, ⟪hHat M n D μ lam, M.ψ x⟫_ℝ = alg1 M n D μ lam x := by
  constructor
  · intro h
    have hres (y : Hx) :
        (n : ℝ)⁻¹ • ∑ i, ((D i).2.2 - ⟪y, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1 =
        EnYphi M n D - SHat M n D y := by
      simp only [sub_smul, Finset.sum_sub_distrib, smul_sub, EnYphi, sh_apply, synth,
        LinearMap.coe_mk, AddHom.coe_mk, real_inner_comm]
    have he : empObj M n D μ lam = fun y =>
        ⟪EnYphi M n D - SHat M n D y, RzHat M n D μ (EnYphi M n D - SHat M n D y)⟫_ℝ +
          lam * ‖y‖ ^ 2 := by funext y; rw [empObj, hres]
    rw [he]
    exact unique_min (A := SHat M n D) (ridge_positive (sz_pos M D) hμ) hlam (EnYphi M n D) h
  · intro x
    have hy : EnYphi M n D = (n : ℝ)⁻¹ • synth (fun i => M.ϕ (D i).1) (Yvec D) := rfl
    rw [hHat, hy, star_apply, rz_values M D hn hμ, tx_solve M D hn hμ hlam,
      real_inner_comm, synth_inner]
    rfl
