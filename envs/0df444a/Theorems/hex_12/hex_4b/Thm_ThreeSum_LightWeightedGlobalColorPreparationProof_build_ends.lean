-- Prove2me | Theorems.hex_12.hex_4b.Thm_ThreeSum_LightWeightedGlobalColorPreparationProof_build_ends
-- name    : ThreeSum.LightWeightedGlobalColorPreparationProof.build_ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:18:49.530649+00:00
-- url     : https://prove2.me/theorems/124bbe65-0eba-43f0-9f75-3489c60ee9cb
-- title:
--   Light Weighted Global Color Preparation Proof: build ends
-- statement:
--   The nonempty branch executes both signed source matrices, the full carry
--   menu and every original-position requester, then writes its runtime header.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryColorPreparationProof.lean#L205-L396
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryColorPreparationProof.lean#L205-L396

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_ee.hex_0d.Def_Submission_Weighted_Global_TernaryColorPreparationLayout
import Definitions.hex_d7.hex_c2.Def_Submission_Weighted_Global_LightTernaryColorPreparationProof
import Theorems.hex_ae.hex_f8.Thm_ThreeSum_Karatsuba_CoeffBound_mem

set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedGlobalColorPreparationProof
open Light LightWeightedGlobalColorPreparation
open LightColorParametersCosts
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem ThreeSum.LightWeightedGlobalColorPreparationProof.build_ends {lim : Limits} {radix n U R J q menu depth src params row free : ℕ}
    (μ : ℕ→ℤ) (A B C : List ℤ) (hb : 1<radix)
    (bounds : Bounds lim radix n U J depth)
    (hparams : params+19≤free) (hparams9 : 9≤params)
    (hspace : arenaFree free n (width n) A.length B.length C.length J U≤lim.space)
    (hR : (R:ℤ)≤lim.word) (hq : (q:ℤ)≤lim.word) (hmenu : (menu:ℤ)≤lim.word)
    (hUread : μ (params-9)=(U:ℤ)) (hRread : μ (params-8)=(R:ℤ))
    (hJread : μ (params-7)=(J:ℤ)) (hqread : μ (params-5)=(q:ℤ))
    (hmenuread : μ (params-3)=(menu:ℤ)) (hbits : μ params=(Scales.inputBits n:ℤ))
    (hAread : ∀i<A.length, μ (LightTernaryColorPrelude.av free n+i)=A.getD i 0)
    (hBread : ∀i<B.length, μ (LightTernaryColorPrelude.bv free n+i)=B.getD i 0)
    (hCread : ∀i<C.length, μ (LightTernaryColorPrelude.cv free n+i)=C.getD i 0)
    (hA : ∀z∈A, |z|≤(U:ℤ)) (hB : ∀z∈B, |z|≤(U:ℤ)) (hC : ∀z∈C, |z|≤(U:ℤ))
    (ha : A.length≤n) (hbLen : B.length≤n) (hc : C.length≤n) :
    Ends lim (program radix) depth (buildBody radix)
      ⟨frame [src,n,params,row,free,free,LightTernaryColorPrelude.av free n,A.length,
        LightTernaryColorPrelude.bv free n,B.length,LightTernaryColorPrelude.cv free n,C.length],μ⟩
      (buildTime A.length B.length C.length J U)
      (fun σ=>σ.loc 0=(headerAt free n (width n):ℤ) ∧
        Built μ σ.mem free n U R J q menu radix A B C) := by sorry
