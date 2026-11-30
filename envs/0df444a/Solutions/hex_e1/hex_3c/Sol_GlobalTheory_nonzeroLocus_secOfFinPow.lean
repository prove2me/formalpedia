-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_secOfFinPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:26:07.186126+00:00
-- url     : https://prove2.me/submissions/1c8fef45-9d00-4209-b214-e0226dfd342e

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_91.hex_a2.Thm_GlobalTheory_nonzeroLocus_chartSec_id
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution {f : Y ⟶ X} (hn : 1 ≤ n)
    (s : (LB.LinComb L (K := Fin n) (fun _ => f) (fun _ => 1)).Sec) :
    nonzeroLocus (secOfFinPow s) = nonzeroLocus s := nonzeroLocus_chartSec_id _ s fun _ j hy => ⟨fun _ _ => j ⟨0, hn⟩, mem_powChart.2 (mem_pull.2 (Set.mem_iInter.1 hy ⟨0, hn⟩))⟩
end GlobalTheory
