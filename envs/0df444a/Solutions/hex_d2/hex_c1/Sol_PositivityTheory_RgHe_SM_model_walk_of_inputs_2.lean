-- Prove2me | solution 2 for PositivityTheory.RgHe.SM.model_walk_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:47:11.740623+00:00
-- url     : https://prove2.me/submissions/d3d519c4-90bb-4c02-b67b-7772a1bf6ac7

import Definitions.hex_69.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ExistsDs
import Definitions.hex_a1.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_NonVanishing
import Definitions.hex_a3.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpaces
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
import Definitions.hex_2c.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_EmbRow
import Definitions.hex_34.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ModelWalkOfInputs
import Theorems.hex_7e.hex_93.Thm_PositivityTheory_RgHe_SM_stepM_of
import Theorems.hex_c0.hex_ec.Thm_PositivityTheory_RgHe_SM_irr
import Theorems.hex_e9.hex_b3.Thm_PositivityTheory_RgHe_SM_keyId
import Theorems.hex_2a.hex_3e.Thm_PositivityTheory_RgHe_SM_phiEq
import Theorems.hex_66.hex_27.Thm_PositivityTheory_RgHe_SM_zero_proof


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
namespace PositivityTheory.RgHe.SM
theorem _root_.solution : Models → OfInt → Seed → DecEx2 → StepM := stepM_of keyId zero_proof phiEq irr
end PositivityTheory.RgHe.SM
