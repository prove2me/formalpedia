-- Prove2me | Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
-- name    : ThreeSum.LightBalancedOffset.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:40:44.302876+00:00
-- url     : https://prove2.me/theorems/16786a0e-1055-438b-af63-e6702aa4deb0
-- title:
--   Light Balanced Offset: program meets
-- statement:
--   The Light Balanced Offset construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBalancedOffset.lean#L83-L102
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBalancedOffset.lean#L83-L102

import Definitions.hex_b5.hex_97.Def_Submission_ThreeSum_LightCyclic
import Definitions.hex_45.hex_dd.Def_Submission_ThreeSum_LightMinimum
import Definitions.hex_a6.hex_7b.Def_Submission_ThreeSum_LightBalancedOffset
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightBalancedOffset
open Light Karatsuba CyclicFold LightKaratsuba Finset
open scoped BigOperators
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ThreeSum.LightBalancedOffset.program_meets
    {μ : ℕ → ℤ} {k a b prod dst work p U : ℕ} [NeZero p]
    (F H : ZMod p → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hpn : p ≤ 2^k)
    (hAseg : Seg μ a (padTo (2^k) (vector p F)))
    (hBseg : Seg μ b (padTo (2^k) (vector p (fun z => H (-z)))))
    (hA : CoeffBound (vector p F) (U : ℤ))
    (hB : CoeffBound (vector p (fun z => H (-z))) (U : ℤ))
    (haf : a+2^k ≤ work) (hbf : b+2^k ≤ work)
    (hpf : prod+2*2^k ≤ work) (hdf : dst+p ≤ work)
    (hsep : Apart prod (2*2^k) dst p)
    (hspace : work+8*2^k ≤ lim.space)
    (hword : (LightKaratsuba.wordBound (2^k) U : ℤ) ≤ lim.word)
    (hd : d+k+3 ≤ lim.depth) :
    Meets lim program 0 d [2^k,a,b,prod,dst,work,p] μ (time k p)
      (fun r μ' => r = (offset F H : ℤ) ∧
        (∀ j < work, (j < prod ∨ prod+2*2^k ≤ j) →
          (j < dst ∨ dst+p ≤ j) → μ' j = μ j)) := by sorry
