-- Prove2me | Theorems.hex_31.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockChainSum_gPoly_chain_71abaf7c0441
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockChainSum_gPoly_chain_71abaf7c0441
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:06.467866+00:00
-- url     : https://prove2.me/theorems/310cf39f-6564-5c8c-a64b-2005a6a6b4b6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Chain Sum g Poly chain 71abaf7c0441: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Chain Sum g Poly chain 71abaf7c0441
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Chain Sum g Poly chain 71abaf7c0441 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Chain Sum g Poly chain 71abaf7c0441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockChainSum.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockChainSum.lean#L28-L38

import Mathlib
import Definitions.hex_6e.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockChainSum
import Definitions.hex_6a.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepLocal
import Definitions.hex_b4.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepBound
import Definitions.hex_b3.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGridSum
import Definitions.hex_02.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IdxAssembleStA
import Definitions.hex_eb.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockChainSum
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.IdxAsm Filter Asymptotics
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockChainSum_gPoly_chain_71abaf7c0441 (D : ℕ) (c : ℕ → ℝ) :
    (fun n : ℕ => ∑ j ∈ Finset.range n, gPoly D c (n - j - 1) j -
      (∑ i ∈ Finset.range (D + 1), c i) * (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockChainSum».«gPoly_chain» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockChainSum_gPoly_chain_71abaf7c0441
