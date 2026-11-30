-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.dual_mu_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:54:32.83693+00:00
-- url     : https://prove2.me/submissions/c45d434e-c1cb-46f5-9698-4f6a0eaeef7d

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
import Theorems.hex_00.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_mu_eq_span
import Theorems.hex_bf.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_li_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
namespace GlobalTheory.CompanionTheory.Ar.BT.OpsModel
theorem _root_.solution [IsDomain R] : dualOrder (muOrder R T) = ⊤ := by
  refine eq_top_iff.2 fun g _ => Algebra.subset_adjoin ?_
  let b := Module.Basis.span (li_char (R := R) (T := T))
  let e : muOrder R T →ₗ[R] Submodule.span R (Set.range fun χ : T →* Rˣ => fun t => ((χ t : Rˣ) : R)) :=
    (LinearEquiv.ofEq _ _ (mu_eq_span (R := R) (T := T))).toLinearMap
  refine ⟨(b.constr R g).comp e, fun χ h => ?_⟩
  have : e ⟨_, h⟩ = b χ := by
    apply Subtype.ext
    simp only [b, Module.Basis.span_apply]
    rfl
  rw [LinearMap.comp_apply, this, Module.Basis.constr_basis]
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
