-- Prove2me | Theorems.hex_1a.hex_83.Thm_MindUpload_SharedOffsetAuc_exactPooledRankingCheckUnderSharedOffset
-- name    : MindUpload.SharedOffsetAuc.exactPooledRankingCheckUnderSharedOffset
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T22:30:07.761571+00:00
-- url     : https://prove2.me/theorems/1a83d57b-f3d9-5752-a868-e18f9b391e49
-- title:
--   A finite exact check for pooled AUC under an uncertain shared site offset
-- statement:
--   The validation guide recommends prespecifying how performance is compared on held-out data. Suppose positive and negative examples with integer scores come from two sites. All scores from the second site receive the same unknown integer calibration shift $t$ in the prespecified range $[l,h]$. In the pairwise computation of empirical AUC, count a positive score above a negative one as two units, a tie as one and a loss as zero. Within-site pairs contribute a constant, which we subtract from the required tally.
--
--   For each cross-site pair whose positive example comes from the shifted site, let its cut $b$ be the negative score minus the original positive score; it wins when $t>b$. Put those cuts in the list $I$. For each cross-site pair whose negative example comes from the shifted site, let $b$ be the positive score minus the original negative score; it wins when $t<b$. Put those cuts in $J$. In both cases equality gives a tie. Keep repetitions because a cut can represent several pairs.
--
--   Let $T(t)$ denote the cross-site tally at shift $t$. Prove that $T(t)ge r$ for all integer $t$ in $[l,h]$ if and only if it holds at the shifts in
--   $$igl({l}cup {b,b+1:bin I	ext{ or }bin J}igr)cap[l,h].$$
--   The finite check is exact, not just a bound from checking the endpoints. For instance, $I=[2]$, $J=[0]$ and $[l,h]=[-1,3]$ give two units at each endpoint but zero at shift $1$. This audits ranking sensitivity to a common site correction; it neither assumes independently chosen shifts per pair nor estimates the true calibration shift.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

theorem MindUpload.SharedOffsetAuc.exactPooledRankingCheckUnderSharedOffset
    (inc dec : List ℤ) (lo hi : ℤ) (target : ℕ) :
    let tally : ℤ → ℕ := fun t =>
      (inc.map (fun b => if b < t then 2 else if t = b then 1 else 0)).sum +
      (dec.map (fun b => if t < b then 2 else if t = b then 1 else 0)).sum
    let C := lo :: (inc ++ dec).flatMap (fun b => [b, b+1])
    (∀ t, lo ≤ t → t ≤ hi → target ≤ tally t) ↔
    (∀ t ∈ C, lo ≤ t → t ≤ hi → target ≤ tally t) := by sorry
