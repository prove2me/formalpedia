-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1Vanishing_proof_0b98dbfaf81f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:41:07.599373+00:00
-- url     : https://prove2.me/submissions/ed03c608-2dcc-42e2-805d-c85015d7fcc8

import Mathlib
import Definitions.hex_cf.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsRest
import Definitions.hex_eb.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtGenUniform
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_7a.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenerationOfH1Vanishing
theorem _root_.solution (hU : ClosedPtGenUniform.Statement) (hC : GenNearCover.Statement) :
    GenerationOfH1Vanishing.Statement := by
  intro S _ K _ _ ι _ _ V N hS hH M _ _ _ _ 𝓜 hfin hgr hV e
  obtain ⟨c₂, hc₂⟩ := hH M 𝓜 hfin hgr hV e
  obtain ⟨c₃, hc₃⟩ := hC S K ι V M 𝓜 (fun c => e + c • N) hS hgr hV
    (fun P hP _ => hU S K ι V N hS hH M 𝓜 hfin hgr hV e P hP)
  exact ⟨max c₂ c₃, fun c hc => ⟨hc₂ c (le_of_max_le_left hc), hc₃ c (le_of_max_le_right hc)⟩⟩
end GenerationOfH1Vanishing
end GroundTheory.Heights₂.Heights.HilbertSamuel
