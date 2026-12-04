-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.gaussNorm_add_le_max_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:33:24.100972+00:00
-- url     : https://prove2.me/submissions/9d8c323d-3b65-4d9e-829b-6a18f8269890

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_30.hex_f3.Def_GroundTheory_PAdicHodge_RobbaLazard
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Theorems.hex_3a.hex_e1.Thm_GroundTheory_PAdicHodge_Robba_norm_coeff_le_norm1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f g : Robba K} (hf : f ∈ bounded K) (hg : g ∈ bounded K) :
    norm1 (f + g) ≤ max (norm1 f) (norm1 g) :=
  ciSup_le fun n => (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_coeff_le_norm1 hf n) (norm_coeff_le_norm1 hg n))
end GroundTheory.PAdicHodge.Robba
