-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_Lc_zero_bc4cf8f58431
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:32:00.910543+00:00
-- url     : https://prove2.me/submissions/46125af7-0046-4f00-b8e4-05b83acbfa08

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
theorem _root_.solution : Lc 0 = X ⟨(), 0⟩ * X ⟨(), 1⟩ := rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
