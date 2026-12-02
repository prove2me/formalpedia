-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesArith_proof_7202fe9be9fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:35.493161+00:00
-- url     : https://prove2.me/submissions/0ca3008c-a0fb-4e11-905e-c1185146879c

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
import Theorems.hex_31.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_minimalPrimes_of_mem_divSupp_divSupp_10d481033fab
import Theorems.hex_70.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_component_dims_24cd6d3a9a31
import Theorems.hex_b5.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_apply_eq_fd07f7c3f991
import Theorems.hex_f7.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_coeff_eq_42e11c792858
import Theorems.hex_0c.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_filter_30e48d5f27be
import Theorems.hex_42.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_mem_minimalPrimes_of_mem_divSupp_divSupp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
  ReciprocityTheory.ChartRestriction.G.AI.I1.SwapLoc
noncomputable section
open SwapCyclesAlt
namespace GroundTheory.Heights₂.Heights.Inter
namespace SwapCyclesArith
theorem _root_.solution (hlen2 : LocalLengthMultiplicativity.{0}) : SwapCyclesArith.Statement := by
  intro K _ ι _ P n A A' s s' hP hsA hsA' hnc
  obtain ⟨-, ⟨hPp, -, -⟩, -, hPdim⟩ := hP
  haveI := hPp
  have hPd : ringKrullDim (MRing ι ⧸ P) = ((n + Fintype.card K + 2 : ℕ) : WithBot ℕ∞) := by
    rw [hPdim, show n + 2 + Fintype.card K = n + Fintype.card K + 2 by omega]
  obtain ⟨-, -, -, hs⟩ := hsA
  obtain ⟨-, -, -, hs'⟩ := hsA'
  have hcyc : ((divCycle P s).sum fun W m => m • divCycle W s') =
      (divCycle P s').sum fun W m => m • divCycle W s := by
    ext U
    rw [sum_apply_eq, sum_apply_eq]
    exact coeff_eq hlen2 hPd hs hs' hnc
  refine ⟨fun U hUr hU => component_dims hPd hs hs' hnc hUr hU,
    fun W hW U hU => mem_minimalPrimes_of_mem_divSupp_divSupp hPd hs hs' hnc hW hU, hcyc, ?_, ?_⟩
  · classical
    simp only [horCycle]
    rw [sum_filter, sum_filter, hcyc]
  · classical
    simp only [vertCycle]
    rw [sum_filter, sum_filter, hcyc]
end SwapCyclesArith
end GroundTheory.Heights₂.Heights.Inter
