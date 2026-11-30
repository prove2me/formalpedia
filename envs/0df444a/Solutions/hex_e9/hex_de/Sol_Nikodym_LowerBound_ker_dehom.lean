-- Prove2me | solution 1 for Nikodym.LowerBound.ker_dehom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:13:08.270379+00:00
-- url     : https://prove2.me/submissions/0a9882d5-9614-4df7-9bf5-2b61dec6ea04

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_fe.hex_f4.Thm_Nikodym_LowerBound_dehom_eq_evalRingHom_comp_finSuccEquiv
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution :
    RingHom.ker (dehom : MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin d) K) =
      Ideal.span {X 0 - 1} := by
  have h : RingHom.ker (dehom : MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin d) K) =
      RingHom.ker (dehom (K := K) (d := d)).toRingHom := rfl
  rw [h, dehom_eq_evalRingHom_comp_finSuccEquiv, ← RingHom.comap_ker, Polynomial.ker_evalRingHom]
  change Ideal.comap (finSuccEquiv K d).toRingEquiv _ = _
  rw [← Ideal.map_symm (finSuccEquiv K d).toRingEquiv, Ideal.map_span, Set.image_singleton]
  congr 2
  apply (finSuccEquiv K d).toRingEquiv.injective
  rw [RingEquiv.apply_symm_apply]
  simp [finSuccEquiv_X_zero]
end Nikodym.LowerBound
