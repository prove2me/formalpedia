-- Prove2me | Theorems.hex_31.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_minimalPrimes_of_mem_divSupp_divSupp_10d481033fab
-- name    : P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_minimalPrimes_of_mem_divSupp_divSupp_10d481033fab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:17:46.413306+00:00
-- url     : https://prove2.me/theorems/316ce70d-9fc0-5761-9cfb-73699161bde6
-- title:
--   P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt mem minimal Primes of mem div Supp div Supp 10d481033fab: P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt mem minimal Primes of mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt mem minimal Primes of mem div Supp div Supp 10d481033fab construction uses the P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt mem minimal Primes of mem div Supp div Supp 10d481033fab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSwapCycles.lean#L88-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSwapCycles.lean#L88-L111

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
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
open GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_minimalPrimes_of_mem_divSupp_divSupp_10d481033fab {P W U : Ideal (MRing ι)} [P.IsPrime]
    {s s' : MRing ι} {m : ℕ} (hP : ringKrullDim (MRing ι ⧸ P) = ((m + 2 : ℕ) : WithBot ℕ∞))
    (hs : s ∉ P) (hs' : s' ∉ P) (hnc : ∀ W, W ∈ divSupp P s → W ∉ divSupp P s')
    (hW : W ∈ divSupp P s) (hU : U ∈ divSupp W s') :
    U ∈ (P ⊔ Ideal.span {s} ⊔ Ideal.span {s'}).minimalPrimes := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«SwapCyclesAlt».«mem_minimalPrimes_of_mem_divSupp_divSupp» := P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_minimalPrimes_of_mem_divSupp_divSupp_10d481033fab
