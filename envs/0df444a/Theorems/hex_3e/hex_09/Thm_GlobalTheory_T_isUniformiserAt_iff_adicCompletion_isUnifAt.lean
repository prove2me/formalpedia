-- Prove2me | Theorems.hex_3e.hex_09.Thm_GlobalTheory_T_isUniformiserAt_iff_adicCompletion_isUnifAt
-- name    : GlobalTheory.T.isUniformiserAt_iff_adicCompletion_isUnifAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:03:27.530739+00:00
-- url     : https://prove2.me/theorems/3e09f08d-bf01-45eb-a26d-44e72c45512d
-- title:
--   T: is Uniformiser At iff adic Completion is Unif At
-- statement:
--   The T construction uses the is Uniformiser At iff adic Completion is Unif At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUniformiserAtIffAdicCompletionIsUnifAtStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUniformiserAtIffAdicCompletionIsUnifAtStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUniformiserAtIffAdicCompletionIsUnifAt
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUniformiserAtIffAdicCompletionIsUnifAtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isUniformiserAt_iff_adicCompletion_isUnifAt : ∀ {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ), IsUniformiserAt K v (x : v.adicCompletion K) ↔ Formalism.L2.Host.IsUnifAt v x := by sorry
