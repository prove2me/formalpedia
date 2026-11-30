-- Prove2me | solution 1 for GlobalTheory.T.eigen_frame_of_unit_det_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:59:32.854903+00:00
-- url     : https://prove2.me/submissions/018f73e5-55dd-405f-afe6-bb65fe9193af

import Mathlib
import Definitions.hex_71.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameOfUnitDetChange
import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_ba.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameOfUnitDetChangeStatement
import Theorems.hex_c8.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_FrameUnit_isEigFrame_of_isUnit_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (R : Type) [CommRing R] (G : Over S) [GrpObj G] [IsCommMonObj G] (x : Sp R ⟶ S) (O : Type) [CommRing O] (act : OAct O G) (σ : O →+* R) (n : ℕ) (u v : Fin n → (epsAt x ⟶ G)) (C : Matrix (Fin n) (Fin n) R), IsEigFrame act x σ u → (∀ i, IsComb (C i) u (v i)) → IsUnit C.det → IsEigFrame act x σ v := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FrameUnit.isEigFrame_of_isUnit_det | exact GlobalTheory.CompanionTheory.Ar.FrameUnit.isEigFrame_of_isUnit_det | (intros; apply GlobalTheory.CompanionTheory.Ar.FrameUnit.isEigFrame_of_isUnit_det <;> assumption)
end _root_.GlobalTheory.T
