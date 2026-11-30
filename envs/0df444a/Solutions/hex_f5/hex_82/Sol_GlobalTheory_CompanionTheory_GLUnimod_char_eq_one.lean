-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GLUnimod.char_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:26:04.849553+00:00
-- url     : https://prove2.me/submissions/4677f1c6-cb5f-4be9-bd89-969ea7432c67

import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodular
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLUnimod

section
variable {n : ℕ}

theorem aux_conj (χ : GL (Fin n) ℂ →* ℝ≥0) (w g : GL (Fin n) ℂ) : χ (w * g * w⁻¹) = χ g := by
  rw [map_mul, map_mul, mul_comm (χ w), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem aux_ne (χ : GL (Fin n) ℂ →* ℝ≥0) (g : GL (Fin n) ℂ) : χ g ≠ 0 :=
  ((Group.isUnit g).map χ).ne_zero

theorem aux_dgmul (d e : Fin n → ℂˣ) : dg (d * e) = dg d * dg e := by
  apply Units.ext
  show diagonal (fun i => (((d * e) i : ℂˣ) : ℂ)) = diagonal (fun i => (d i : ℂ)) * diagonal (fun i => (e i : ℂ))
  rw [diagonal_mul_diagonal]
  rfl

theorem aux_dgone : dg (1 : Fin n → ℂˣ) = 1 := by
  apply Units.ext
  show diagonal (fun i => (((1 : Fin n → ℂˣ) i : ℂˣ) : ℂ)) = 1
  simp

theorem aux_tv (χ : GL (Fin n) ℂ →* ℝ≥0) {i j : Fin n} (hij : i ≠ j) (c : ℂ) : χ (tv hij c) = 1 := by
  let d : Fin n → ℂˣ := Pi.mulSingle i (Units.mk0 (2:ℂ) two_ne_zero)
  have h1 : dg d * tv hij c = tv hij c * tv hij c * dg d := by
    apply Units.ext
    show diagonal (fun k => (d k : ℂ)) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (fun k => (d k : ℂ))
    rw [transvection_mul_transvection_same _ _ hij]
    have hdi : (d i : ℂ) = 2 := by simp [d]
    have hdj : (d j : ℂ) = 1 := by simp [d, Pi.mulSingle_eq_of_ne hij.symm]
    unfold Matrix.transvection
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [Matrix.single_apply_same, Matrix.single_apply_same, hdi, hdj]; ring
    · rw [Matrix.single_apply_of_ne, Matrix.single_apply_of_ne, mul_zero, zero_mul]
      · exact fun hh => h ⟨hh.1.symm, hh.2.symm⟩
      · exact fun hh => h ⟨hh.1.symm, hh.2.symm⟩
  have h2 := congrArg χ h1
  rw [map_mul, map_mul, map_mul, mul_comm (χ (dg d))] at h2
  have h3 := mul_right_cancel₀ (aux_ne χ (dg d)) h2
  have h4 : χ (tv hij c) * χ (tv hij c) = χ (tv hij c) * 1 := by rw [mul_one]; exact h3.symm
  exact mul_left_cancel₀ (aux_ne χ _) h4

theorem aux_dg (χ : GL (Fin n) ℂ →* ℝ≥0) (hz : ∀ z : GL (Fin n) ℂ, (∀ g, z * g = g * z) → χ z = 1)
    (d : Fin n → ℂˣ) : χ (dg d) = 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : dg d = 1 := by
      subst hn
      apply Units.ext; ext a; exact a.elim0
    rw [this, map_one]
  let ψ : (Fin n → ℂˣ) →* ℝ≥0 :=
    { toFun := fun d => χ (dg d)
      map_one' := by simp only [aux_dgone, map_one]
      map_mul' := fun a b => by simp only [aux_dgmul, map_mul] }
  let i0 : Fin n := ⟨0, hn⟩
  have hsw : ∀ (i : Fin n) (a : ℂˣ), ψ (Pi.mulSingle i a) = ψ (Pi.mulSingle i0 a) := by
    intro i a
    let σ : Equiv.Perm (Fin n) := Equiv.swap i i0
    have hσ : σ * σ = 1 := Equiv.swap_mul_self _ _
    let w : GL (Fin n) ℂ :=
      { val := σ.permMatrix ℂ
        inv := σ.permMatrix ℂ
        val_inv := by rw [← Matrix.permMatrix_mul, hσ, Matrix.permMatrix_one]
        inv_val := by rw [← Matrix.permMatrix_mul, hσ, Matrix.permMatrix_one] }
    have e : w * dg (Pi.mulSingle i0 a) * w⁻¹ = dg (Pi.mulSingle i a) := by
      apply Units.ext
      show σ.permMatrix ℂ * diagonal (fun k => ((Pi.mulSingle i0 a : Fin n → ℂˣ) k : ℂ)) * σ.permMatrix ℂ
        = diagonal (fun k => ((Pi.mulSingle i a : Fin n → ℂˣ) k : ℂ))
      rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      have hs : σ.symm = σ := Equiv.symm_swap _ _
      rw [hs, Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, Matrix.submatrix_diagonal_equiv]
      congr 1
      funext k
      show ((Pi.mulSingle i0 a : Fin n → ℂˣ) (σ k) : ℂ) = _
      congr 1
      by_cases hk : k = i
      · subst hk
        have : σ k = i0 := Equiv.swap_apply_left _ _
        rw [this, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · have : σ k ≠ i0 := by
          intro h
          apply hk
          have := congrArg σ h
          rw [show σ (σ k) = k from Equiv.swap_apply_self _ _ _,
            show σ i0 = i from Equiv.swap_apply_right _ _] at this
          exact this
        rw [Pi.mulSingle_eq_of_ne this, Pi.mulSingle_eq_of_ne hk]
    show χ (dg (Pi.mulSingle i a)) = χ (dg (Pi.mulSingle i0 a))
    rw [← e, aux_conj]
  have hprod : ∀ d : Fin n → ℂˣ, ψ d = ψ (Pi.mulSingle i0 (∏ i, d i)) := by
    intro d
    conv_lhs => rw [← Finset.univ_prod_mulSingle d]
    rw [map_prod]
    simp_rw [hsw]
    rw [← map_prod]
    congr 1
    exact (map_prod (MonoidHom.mulSingle (fun _ : Fin n => ℂˣ) i0) d Finset.univ).symm
  have hsc : ∀ b : ℂˣ, ψ (Pi.mulSingle i0 b) = 1 := by
    intro b
    obtain ⟨z, hz'⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) hn
    have z0 : z ≠ 0 := by
      intro h; rw [h, zero_pow hn.ne'] at hz'; exact b.ne_zero hz'.symm
    have h1 : ψ (fun _ => Units.mk0 z z0) = 1 := by
      refine hz _ fun g => ?_
      apply Units.ext
      show diagonal (fun _ : Fin n => z) * g.val = g.val * diagonal (fun _ : Fin n => z)
      ext a c
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    rw [hprod] at h1
    have : (∏ _i : Fin n, Units.mk0 z z0) = b := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]; exact hz'
    rwa [this] at h1
  show ψ d = 1
  rw [hprod, hsc]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLUnimod
variable {n : ℕ}
theorem _root_.solution (χ : GL (Fin n) ℂ →* ℝ≥0)
    (hz : ∀ z : GL (Fin n) ℂ, (∀ g, z * g = g * z) → χ z = 1) (g : GL (Fin n) ℂ) : χ g = 1  := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℂ, M.det ≠ 0 → ∀ g : GL (Fin n) ℂ, g.val = M → χ g = 1 := by
    intro M hM
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∀ g : GL (Fin n) ℂ, g.val = M → χ g = 1) M hM ?_ ?_ ?_
    · intro D hD g hg
      have h0 : ∀ i, D i ≠ 0 := by
        intro i hi
        rw [Matrix.det_diagonal] at hD
        exact hD (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have : g = dg (fun i => Units.mk0 (D i) (h0 i)) := by
        apply Units.ext; rw [hg]; rfl
      rw [this]; exact aux_dg χ hz _
    · intro t g hg
      have : g = tv t.hij t.c := by
        apply Units.ext; rw [hg]; rfl
      rw [this]; exact aux_tv χ t.hij t.c
    · intro A B hA hB ihA ihB g hg
      let a : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero A hA
      let b : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero B hB
      have : g = a * b := by
        apply Units.ext; rw [hg]; rfl
      rw [this, map_mul, ihA a rfl, ihB b rfl, mul_one]
  exact key g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero g rfl

