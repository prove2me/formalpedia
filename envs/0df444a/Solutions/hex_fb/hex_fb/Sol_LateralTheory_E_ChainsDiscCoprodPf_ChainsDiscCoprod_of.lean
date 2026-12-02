-- Prove2me | solution 1 for LateralTheory.E.ChainsDiscCoprodPf.ChainsDiscCoprod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:48.749101+00:00
-- url     : https://prove2.me/submissions/d3c3e759-9845-4e80-bdbc-7f9edec9171c

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_e8.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_ChainsDiscCoprodPf
import Theorems.hex_8a.hex_83.Thm_LateralTheory_E_ChainsDiscCoprodPf_degColimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChainsDiscCoprodPf
variable (R : Type) [CommRing R]
namespace LateralTheory.E.ChainsDiscCoprodPf
theorem _root_.solution : LateralTheory.E.CoprodPf.ChainsDiscCoprod := by
  intro R _ ι P Q p ⟨hc⟩
  exact ⟨HomologicalComplex.isColimitOfEval _ _ (fun i => (degColimit R P Q p hc i).some)⟩
end LateralTheory.E.ChainsDiscCoprodPf
