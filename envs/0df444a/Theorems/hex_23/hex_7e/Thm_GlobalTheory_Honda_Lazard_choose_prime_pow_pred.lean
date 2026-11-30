-- Prove2me | Theorems.hex_23.hex_7e.Thm_GlobalTheory_Honda_Lazard_choose_prime_pow_pred
-- name    : GlobalTheory.Honda.Lazard.choose_prime_pow_pred
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:26:42.544037+00:00
-- url     : https://prove2.me/theorems/237e2c7b-52d6-429a-a06c-6845b1c760d7
-- title:
--   Lazard: choose prime pow pred
-- statement:
--   The Lazard construction uses the choose prime pow pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LazardBinomialNormUltrametric.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LazardBinomialNormUltrametric.lean#L43-L58

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.Lazard

theorem GlobalTheory.Honda.Lazard.choose_prime_pow_pred {l : ℕ} (hp : l.Prime) (i : ℕ) (hi : 0 < i) :
    ∃ m : ℕ, ¬ l ∣ m ∧ (l ^ i).choose (l ^ (i - 1)) = l * m := by sorry
