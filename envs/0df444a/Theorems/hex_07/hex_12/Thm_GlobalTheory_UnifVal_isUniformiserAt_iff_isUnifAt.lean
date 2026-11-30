-- Prove2me | Theorems.hex_07.hex_12.Thm_GlobalTheory_UnifVal_isUniformiserAt_iff_isUnifAt
-- name    : GlobalTheory.UnifVal.isUniformiserAt_iff_isUnifAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:13:34.296745+00:00
-- url     : https://prove2.me/theorems/07120004-75d4-5a46-a0cb-6581cc2493ce
-- title:
--   Unif Val: is Uniformiser At iff is Unif At
-- statement:
--   The Unif Val construction uses the is Uniformiser At iff is Unif At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUniformiserAtIffAdicCompletionIsUnifAt.lean#L38-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUniformiserAtIffAdicCompletionIsUnifAt.lean#L38-L111

import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_b0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUniformiserAtIffAdicCompletionIsUnifAt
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
noncomputable section
open GlobalTheory GlobalTheory.UnifVal
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem GlobalTheory.UnifVal.isUniformiserAt_iff_isUnifAt (x : (v.adicCompletion K)ˣ) :
    IsUniformiserAt K v (x : v.adicCompletion K) ↔ Formalism.L2.Host.IsUnifAt v x := by sorry
