-- Prove2me | Theorems.hex_19.hex_b9.Thm_ThreeSum_LightTernaryLookup_inverse_meets
-- name    : ThreeSum.LightTernaryLookup.inverse_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:39:52.785582+00:00
-- url     : https://prove2.me/theorems/19b9fce0-6a8c-4903-8b13-dff95a901ad7
-- title:
--   Light Ternary Lookup: inverse meets
-- statement:
--   The Light Ternary Lookup construction uses the inverse meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryLookup.lean#L105-L149
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryLookup.lean#L105-L149

import Definitions.hex_13.hex_49.Def_Submission_ThreeSum_LightBandLookup
import Definitions.hex_b3.hex_58.Def_Submission_ThreeSum_LightTernaryCell
import Definitions.hex_dc.hex_db.Def_Submission_ThreeSum_LightTernaryLookup
import Theorems.hex_d0.hex_63.Thm_ThreeSum_LightTernaryCell_inverse_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryLookup
open Light ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightTernaryLookup.inverse_meets {pMain pSearch pCell a n powers W L src j0 j1 j2 d U : ℕ}
    (hmain : P[pMain]? = some (body pSearch pCell))
    (hsearch : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (hcell : P[pCell]? = some LightTernaryCell.inverseBody)
    (μ : ℕ → ℤ) (codes : ℕ → ℤ) (q : Fin 3) (f : Fin 3 → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hsrc : src+n ≤ lim.space)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (a+i) = codes i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i k, i < k → k < n → codes i < codes k)
    (hj0 : j0 < n) (hj1 : j1 < n) (hj2 : j2 < n)
    (hr0 : μ (src+j0) = f 0) (hr1 : μ (src+j1) = f 1)
    (hr2 : μ (src+j2) = f 2)
    (hf : ∀ e, |f e| ≤ U) (hvalue : 4 * (U : ℤ) + 3 ≤ lim.word)
    (hL : L ≤ W) (hn : n < 2^L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [a,n,powers,L,q.val,codes j0,codes j1,codes j2,src]
      μ (time L) (fun r μ' => r = ThreeSum.TernaryQuery.inverseDigit f q ∧ μ' = μ) := by sorry
