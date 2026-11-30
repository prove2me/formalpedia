-- Prove2me | Theorems.hex_0e.hex_7a.Thm_ThreeSum_LightExtensionMultiplyCell_meets
-- name    : ThreeSum.LightExtensionMultiplyCell.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:15:16.227365+00:00
-- url     : https://prove2.me/theorems/0e7a7298-7de9-4661-8b53-e3fd09562e22
-- title:
--   Light Extension Multiply Cell: meets
-- statement:
--   The Light Extension Multiply Cell construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightExtensionMultiplyCell.lean#L30-L122
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightExtensionMultiplyCell.lean#L30-L122

import Definitions.hex_65.hex_b3.Def_Submission_ThreeSum_LightExtensionQuotientSearch
import Definitions.hex_de.hex_84.Def_Submission_ThreeSum_LightExtensionMultiplyCell
import Theorems.hex_20.hex_ef.Thm_ThreeSum_LightCoefficientDecode_meets
import Theorems.hex_cb.hex_0e.Thm_ThreeSum_LightExtensionQuotientPredicate_Procs_meets
import Theorems.hex_1c.hex_4d.Thm_ThreeSum_LightPairSearch_meets
import Theorems.hex_b1.hex_11.Thm_ThreeSum_LightPolynomialCoefficient_meets
import Theorems.hex_c0.hex_16.Thm_ThreeSum_LightPolynomialProductArray_meets
import Theorems.hex_36.hex_5d.Thm_ThreeSum_LightPolynomialProductCheck_meets
import Theorems.hex_f7.hex_c9.Thm_ThreeSum_LightPolynomialQuotientCheck_Procs_meets
import Theorems.hex_23.hex_5f.Thm_ThreeSum_LightPrimeAddArray_meets
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightExtensionMultiplyCell
open Light LightExtensionQuotientPredicate
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
attribute [local instance] ThreeSum.LightExtensionMultiplyCell._p2m_local_instance_2d48f70718_8
variable {lim : Limits} {P : Program} {depth : ℕ}

theorem ThreeSum.LightExtensionMultiplyCell.meets {proc pDecode pSearch pDigit pDivide ctx q x y : ℕ}
    (C : Layout) (hmain : P[proc]?=some (body pDecode pSearch pDigit))
    (hdecode : P[pDecode]?=some (LightCoefficientDecode.body pDigit))
    (hdigit : P[pDigit]?=some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (f : ℕ → ℕ) (mul : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : depth+7 < lim.depth)
    (hp : 1 < C.p) (hq : 0 < q) (hx : x < q) (hy : y < q)
    (H : Seg μ ctx (header C)) (hctx : ctx+10 ≤ C.a)
    (hpow : C.powers+(2*C.dim+1) ≤ C.a)
    (hmod : C.modulus+(C.dim+1) ≤ C.a)
    (hab : C.a+C.dim ≤ C.b) (hbh : C.b+C.dim ≤ C.h)
    (hh : C.h+C.dim ≤ C.remainder) (hr : C.remainder+2*C.dim ≤ C.productWork)
    (hprod : C.productWork+2*C.dim ≤ C.sumWork)
    (hspace : C.sumWork+2*C.dim ≤ lim.space)
    (hpowRead : ∀ i ≤ 2*C.dim, μ (C.powers+i)=((C.p^i : ℕ) : ℤ))
    (hfRead : ∀ i < C.dim+1, μ (C.modulus+i)=(f i : ℤ))
    (hfBound : ∀ i < C.dim+1, f i < C.p)
    (hword : (word C q ctx : ℤ) ≤ lim.word)
    (hspec : ∀ a < q, ∀ b < q,
      let z := LightPairSearch.first (LightPairSearch.goodCode q
        (LightExtensionQuotientSearch.good C (digits C.p a) (digits C.p b) f)) (q*q)
      0 < z ∧ z ≤ q*q ∧ (z-1)%q=mul a b)
    (hsearch : ∀ ν, Seg ν ctx (header C) →
      (∀ i ≤ 2*C.dim, ν (C.powers+i)=((C.p^i : ℕ) : ℤ)) →
      (∀ i < C.dim, ν (C.a+i)=(digits C.p x i : ℤ)) →
      (∀ i < C.dim, ν (C.b+i)=(digits C.p y i : ℤ)) →
      (∀ i < C.dim+1, ν (C.modulus+i)=(f i : ℤ)) →
      Meets lim P pSearch (depth+1) [q,ctx] ν (searchTime C q)
        (fun z ξ => z=(LightPairSearch.first (LightPairSearch.goodCode q
          (LightExtensionQuotientSearch.good C (digits C.p x) (digits C.p y) f)) (q*q) : ℤ) ∧
          Kept ν ξ C.h)) :
    Meets lim P proc depth [x,y,ctx,C.p,C.dim,C.powers,C.a,C.b,q] μ (time C q)
      (fun z ν => z=(mul x y : ℤ) ∧ Kept μ ν C.a) := by sorry
