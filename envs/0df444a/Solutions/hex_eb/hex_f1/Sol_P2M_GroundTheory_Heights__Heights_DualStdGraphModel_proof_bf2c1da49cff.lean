-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStdGraphModel_proof_bf2c1da49cff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:19.610441+00:00
-- url     : https://prove2.me/submissions/5928e188-73cb-48d1-a63e-c752f8331dcf

import Mathlib
import Definitions.hex_24.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DualStdModelField
import Definitions.hex_ff.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdImageBot
import Definitions.hex_3e.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdGraphModel
import Theorems.hex_10.hex_56.Thm_P2M_GroundTheory_Heights__Heights_StandardDualGraphModel_modelMap_injective_70433ddf4f8c
import Theorems.hex_57.hex_98.Thm_P2M_GroundTheory_Heights__Heights_StandardDualGraphModel_modelMap_comp_graphMap_ac556f28fa39

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open StandardDualGraphModel
namespace GroundTheory.Heights₂.Heights
namespace DualStdGraphModel
theorem _root_.solution : DualStdGraphModel.Statement := by
  intro K _ _ i T _ _ b
  rw [← modelMap_comp_graphMap b]
  ext f
  rw [graphIdeal, RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ (modelMap_injective b)]
end DualStdGraphModel
end GroundTheory.Heights₂.Heights
