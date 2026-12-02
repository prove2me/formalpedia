-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.modKer_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T17:32:19.319161+00:00
-- url     : https://prove2.me/submissions/c45d40b7-452a-435b-a4bd-9518fbd7795c

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_33.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CongruenceSubgroupOfFormAutomorphisms
import Theorems.hex_c1.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_finite_quot_multiplesSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {R : Type} [Ring R] {L : Type} [AddCommGroup L] [Module R L]
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution [Module.Finite ℤ L] {N : ℕ} (hN : 0 < N) :
    (modKer R L N).FiniteIndex := by
  have := finite_quot_multiplesSub (L := L) hN
  have : Finite (Function.End (L ⧸ multiplesSub L N)) := inferInstanceAs (Finite (_ → _))
  exact Subgroup.finiteIndex_ker _
end GlobalTheory.CompanionTheory.Ar.Cusp
