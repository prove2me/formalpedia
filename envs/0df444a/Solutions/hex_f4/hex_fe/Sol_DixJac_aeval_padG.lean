-- Prove2me | solution 1 for DixJac.aeval_padG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:12.872899+00:00
-- url     : https://prove2.me/submissions/b048c67c-843f-4c5e-a4d1-6c40f55b492d

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
public import Theorems.hex_6c.hex_1b.Thm_DixJac_padG_apply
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
theorem _root_.solution (hn : 3 ≤ n) (q : Fin 3 → K) (u : Fin 3 ⊕ Fin (n - 3)) :
    (padG (K := K) hn).aeval (padPoint hn q) (padEquiv hn u) =
      Sum.elim ((cG (K := K)).aeval q) 0 u := by
  rcases u with a | b
  · simp only [MvPolynomial.RegularFunction.aeval, padG_apply, padCoord, aeval_rename,
      Sum.elim_inl]
    have : padPoint hn q ∘ padEquiv hn ∘ Sum.inl = q := by
      funext c
      simp [padPoint]
    rw [this]
  · simp [MvPolynomial.RegularFunction.aeval, padG_apply, padCoord, padPoint]
end DixJac
