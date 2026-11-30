-- Prove2me | Theorems.hex_12.hex_fb.Thm_CollectiveTreeExploration_Async_Aux_deletion_bound
-- name    : CollectiveTreeExploration.Async.Aux.deletion_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:00:15.612793+00:00
-- url     : https://prove2.me/theorems/12fbacae-d503-5313-a069-28944888c76a
-- title:
--   Deletion inequality for the fractional minimizer
-- statement:
--   Let $T$ be a tree of the continuous tree-mining game, $k\ge2$, $\varepsilon=\log(4/3)/\log(2k)$, and let $y^-$ be the minimizer of the multiscale power regularizer $\Phi_T$. Delete a non-root leaf $l$ (some other leaf survives), suppressing its parent if it is a non-root vertex left with one child, and let $y^+$ be the minimizer on the resulting tree $T^+$. Assume every leaf of $T$ carries mass $y^-_\ell\ge 1/2$.
--
--   Then, with the transport distance measured in the metric $d$ of $T$ before the deletion,
--
--   $$\mathrm{OT}_d(y^-,y^+)\ \le\ \frac{32\log(2k)}{\varepsilon}\,\bigl(\Phi_{T^+}(y^+)-\Phi_T(y^-)\bigr).$$
--
--   This is (Deletion Eq.) of Section 3.4, which shows that inequality (6) of Proposition 3.3 is preserved by deletions. The source first reduces to $y_l^-=1/2$ by an artificial elongation of the deleted leaf.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, §3.4 pp.12–13 (Deletion Eq.), Lemmas 3.10 and 3.11

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer

namespace CollectiveTreeExploration.Async.Aux

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- (Deletion Eq.) (§3.4, pp.12–13): when a non-root leaf `l` of a game tree is deleted (another
leaf survives) and every leaf carries fractional mass at least `1/2` before the deletion, the
transport `OT_d(y(t⁻), y(t⁺))` of the fractional minimizer, in the metric before the deletion, is at
most `(32 log(2k)/ε) ΔΦ`. -/
theorem deletion_bound (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
    (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    T.OT (T.fracMin k) ((T.delete l).fracMin k) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k *
        ((T.delete l).Phi k ((T.delete l).fracMin k) - T.Phi k (T.fracMin k)) := by sorry

end CollectiveTreeExploration.Async.Aux
