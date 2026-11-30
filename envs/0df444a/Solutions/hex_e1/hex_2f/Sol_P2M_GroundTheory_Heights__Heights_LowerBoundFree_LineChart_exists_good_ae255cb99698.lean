-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_exists_good_ae255cb99698
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:54:45.23838+00:00
-- url     : https://prove2.me/submissions/dd52a806-a1d0-4b34-ae10-ccf322c68508

import Mathlib
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Theorems.hex_34.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_line_ccd128431276
import Theorems.hex_1f.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_mem_mcPts_bot_9fd985db28fb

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
theorem _root_.solution :
    ∃ Ψ : (((k : Unit) → PBlk 2 k) → ℂ) →ₗ[ℂ] (Fin (1 + 1) → ℂ), IsGoodProj (⊥ : Ideal (MRing (PBlk 2))) Ψ := by
  let Ψ0 := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.funUnique Unit (Fin 2)).symm
  refine ⟨Ψ0.toLinearMap, fun z hz h0 => ?_⟩
  obtain ⟨i, hi⟩ := (mem_mcPts_bot z).1 hz
  have hs : segre z = 0 := Ψ0.map_eq_zero_iff.mp h0
  exact hi (by rw [← segre_line z (fun _ => i), hs]; rfl)
end GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
