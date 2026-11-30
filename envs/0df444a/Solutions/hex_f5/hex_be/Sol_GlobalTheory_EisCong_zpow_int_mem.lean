-- Prove2me | solution 1 for GlobalTheory.EisCong.zpow_int_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:04:52.262846+00:00
-- url     : https://prove2.me/submissions/f36e6a70-0d5f-46b3-8899-8884e566dc81

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Theorems.hex_09.hex_73.Thm_GlobalTheory_EisCong_inv_int_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EisCong
theorem _root_.solution {c : ℤ} (h : ¬ (p : ℤ) ∣ c) (e : ℤ) : (c : K) ^ e ∈ pInt p K := by
  rcases e with e | e
  · simpa using pow_mem (intCast_mem (pInt p K) c) e
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem (inv_int_mem h) _
end GlobalTheory.EisCong
