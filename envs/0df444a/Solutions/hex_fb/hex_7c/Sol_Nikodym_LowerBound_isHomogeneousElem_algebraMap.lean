-- Prove2me | solution 1 for Nikodym.LowerBound.isHomogeneousElem_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:50:18.970134+00:00
-- url     : https://prove2.me/submissions/27f131ac-cbfe-49fa-8750-2b792f54cf13

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_38.hex_c5.Thm_Nikodym_LowerBound_algebraMap_eq_mk_aeval
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {p : MvPolynomial (Fin s) K} {e : ℕ} (hp : p.IsHomogeneous e) :
    IsHomogeneousElem J (algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) p) e :=
  ⟨MvPolynomial.aeval y p, by simpa using hp.aeval y hy, (algebraMap_eq_mk_aeval halg p).symm⟩
end Nikodym.LowerBound
