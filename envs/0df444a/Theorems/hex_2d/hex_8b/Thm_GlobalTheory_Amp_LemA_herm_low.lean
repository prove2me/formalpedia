-- Prove2me | Theorems.hex_2d.hex_8b.Thm_GlobalTheory_Amp_LemA_herm_low
-- name    : GlobalTheory.Amp.LemA.herm_low
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:18:09.405339+00:00
-- url     : https://prove2.me/theorems/2d8bad06-dfee-5db3-b8e6-943a3e38a57e
-- title:
--   Lem A: herm low
-- statement:
--   The Lem A construction uses the herm low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean#L113-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean#L113-L120

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {k r : ℕ}

theorem GlobalTheory.Amp.LemA.herm_low (v ξ : Fin (2 * r + k + 1) → ℂ) (hv : ∀ a, v (esI k r a) = 0) (hξ : ∀ i, r ≤ i.val → ξ i = 0) :
    herm (Hpk k r) v ξ = 0 := by sorry
