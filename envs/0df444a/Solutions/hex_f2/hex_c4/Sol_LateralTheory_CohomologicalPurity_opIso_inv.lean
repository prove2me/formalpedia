-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.opIso_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:30.728052+00:00
-- url     : https://prove2.me/submissions/8dacf64b-d5cb-483a-a50f-500021085213

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
import Theorems.hex_74.hex_c8.Thm_LateralTheory_CohomologicalPurity_opIso_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {R : CommRingCat.{0}} (g : R) (U : (Spec R).Opens)
    (hU : U = PrimeSpectrum.basicOpen g) :
    (opIso g U hU).inv ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap R _)) := by
  rw [← opIso_hom g U hU, Iso.inv_hom_id_assoc]
end LateralTheory.CohomologicalPurity
