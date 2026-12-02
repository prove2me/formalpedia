-- Prove2me | solution 1 for UpperTheory.Cb.OffDiagonalContinuation.Sq.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:41:15.530245+00:00
-- url     : https://prove2.me/submissions/c5bda6d9-4195-4f35-bec0-d738897b7841

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
import Theorems.hex_b0.hex_e6.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyMVPf_mono_sch
import Theorems.hex_c3.hex_5e.Thm_UpperTheory_etale_purity_free_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
open UpperTheory UpperTheory.Cb UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]
variable {X : Scheme.{0}} {U V W P : X.Opens}
namespace UpperTheory.Cb.OffDiagonalContinuation
namespace Sq
theorem _root_.solution (c : Sq U V W P) (R : Type) [CommRing R] :
    Cover2 R (sch.map (X.homOfLE c.uw)) (sch.map (X.homOfLE c.vw)) := by
  obtain ⟨rfl, rfl⟩ := c
  exact ⟨Thom.HtpyMVPf.mono_sch _, Thom.HtpyMVPf.mono_sch _, fun _ => UpperTheory.etale_purity_free_cover R X U V⟩
end Sq
end UpperTheory.Cb.OffDiagonalContinuation
