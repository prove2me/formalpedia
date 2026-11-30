-- Prove2me | solution 1 for DixJac.det_jacobian_padG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:11.368799+00:00
-- url     : https://prove2.me/submissions/30e100f6-26a8-48bf-a1bc-ffbb2b5d24b1

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
public import Theorems.hex_6c.hex_1b.Thm_DixJac_padG_apply
public import Theorems.hex_55.hex_3d.Thm_DixJac_det_jacobian_cG
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.nf_monomial
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply



set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial JacobianConjecture
open DixJac
variable {K : Type*} [Field K] {n : ℕ}
namespace DixJac
theorem _root_.solution (hn : 3 ≤ n) : (padG (K := K) hn).Jacobian.det = 1 := by
  classical
  have hinj : Function.Injective (padEquiv hn ∘ Sum.inl : Fin 3 → Fin n) :=
    (padEquiv hn).injective.comp Sum.inl_injective
  have hentry : ∀ u v, (padG (K := K) hn).Jacobian (padEquiv hn u) (padEquiv hn v) =
      pderiv (padEquiv hn u) (padCoord hn v) := fun u v => by
    rw [MvPolynomial.RegularFunction.Jacobian, Matrix.of_apply, padG_apply]
  have hblock : Matrix.reindex (padEquiv hn).symm (padEquiv hn).symm (padG (K := K) hn).Jacobian =
      Matrix.fromBlocks ((cG (K := K)).Jacobian.map (rename (padEquiv hn ∘ Sum.inl))) 0 0 1 := by
    refine Matrix.ext fun u v => ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hentry]
    rcases u with a | a <;> rcases v with b | b
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, MvPolynomial.RegularFunction.Jacobian,
        Matrix.of_apply, padCoord]
      exact pderiv_rename hinj a (cG (K := K) b)
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, padCoord]
      exact pderiv_X_of_ne fun h => Sum.inl_ne_inr ((padEquiv hn).injective h).symm
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, padCoord]
      refine pderiv_eq_zero_of_notMem_vars fun hmem => ?_
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      exact Sum.inl_ne_inr ((padEquiv hn).injective hc)
    · rw [Matrix.fromBlocks_apply₂₂, padCoord, pderiv_X, Pi.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [(padEquiv hn).injective.eq_iff, hab, Ne.symm hab]
  rw [← Matrix.det_reindex_self (padEquiv hn).symm, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, det_jacobian_cG, map_one]
end DixJac
