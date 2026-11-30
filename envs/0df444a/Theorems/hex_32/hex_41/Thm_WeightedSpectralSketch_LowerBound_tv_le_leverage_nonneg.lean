-- Prove2me | Theorems.hex_32.hex_41.Thm_WeightedSpectralSketch_LowerBound_tv_le_leverage_nonneg
-- name    : WeightedSpectralSketch.LowerBound.tv_le_leverage_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:27.375126+00:00
-- url     : https://prove2.me/theorems/3241ef3e-6e8d-5d5f-aaf5-a92d87f16db6
-- title:
--   TV distance of the Yes/No sketches is bounded by weighted leverage (nonnegative weights)
-- statement:
--   Let $E$ be a finite set of coordinates, $A\in\mathbb R^{N\times E}$ a fixed matrix with columns $a_e$, $w\in\mathbb R_{\ge0}^E$ fixed nonnegative base weights and $q\in E$ a query coordinate. Let $(Z_e)_{e\in E}$ be independent copies of the noise $Z=\tfrac12+\mathrm{Beta}(3,3)$ with density (4). Under No the input is $\tilde w_e=w_eZ_e$, and under Yes it is $\tilde w_e=w_eZ_e+\mathbf 1\{e=q\}$. Then
--   $$\mathrm{TV}\big((A\tilde w)_{\mathrm{Yes}},(A\tilde w)_{\mathrm{No}}\big)\le\sqrt{\min\Big\{1,\;10\,\mathrm{lev}_{a_q}\big((w_ea_e)_{e\ne q}\big)\Big\}}.$$
--
--   Lemma 4.4 of the source assumes positive base weights. In the anchored distributions of Section 6 the coordinates outside the edge set have weight $0$, and the same bound is needed there; a zero weight gives a zero column, which does not help represent $a_q$.
--
--   **Formalization Note** The laws are the published `sketchLaw A w (Pi.single q 1)` and `sketchLaw A w 0`, TV is `tvDist`, and the leverage score is valued in $[0,\infty]$.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, p. 12, Lemma 4.4 (applied on p. 22, proof of Lemma 6.1, with the anchored weights (12))

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat

open MeasureTheory Matrix
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound

/-- Lemma 4.4, p. 12, for nonnegative base weights (as used for the anchored weights (12), p. 21,
where coordinates outside the edge set `E` have weight `0`): for a fixed sketch matrix `A`, base
weights `w ≥ 0` and query coordinate `q`,
`TV((A w̃)_{Yes}, (A w̃)_{No}) ≤ √(min{1, 10 lev_{a_q}((A diag(w))_{-q})})`. -/
theorem tv_le_leverage_nonneg {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    (A : Matrix (Fin N) E ℝ) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (q : E) :
    FoundationsRL.DECLower.tvDist (sketchLaw A w (Pi.single q 1)) (sketchLaw A w 0) ≤
      Real.sqrt
        (min 1 (10 * lev (fun e : {e : E // e ≠ q} => w e.1 • Aᵀ e.1) (Aᵀ q))).toReal := by sorry

end WeightedSpectralSketch.LowerBound
