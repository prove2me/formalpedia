-- Prove2me | Theorems.hex_31.hex_ca.Thm_GlobalTheory_LKTrip_HTGroup_psiR_pi_bijective
-- name    : GlobalTheory.LKTrip.HTGroup.psiR_pi_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:08.244184+00:00
-- url     : https://prove2.me/theorems/31ca9bb3-1490-579d-8fb0-452ac0ff923e
-- title:
--   HTGroup: psi R pi bijective
-- statement:
--   The HTGroup construction uses the psi R pi bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRealTensorToProdMatrixAlgebrasInfPlaces.lean#L30-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRealTensorToProdMatrixAlgebrasInfPlaces.lean#L30-L97

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_2e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbOverSumInjective
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeEmbeddingEqTop
import Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKTrip GlobalTheory.LKTrip.HTGroup
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKTrip.HTGroup.psiR_pi_bijective (G : HTGroup p) :
    Function.Bijective (fun x : ℝ ⊗[ℚ] G.C => fun v : InfinitePlace G.F => G.psiR v x) := by sorry
