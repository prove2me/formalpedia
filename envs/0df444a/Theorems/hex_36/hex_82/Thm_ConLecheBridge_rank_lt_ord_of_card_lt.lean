-- Prove2me | Theorems.hex_36.hex_82.Thm_ConLecheBridge_rank_lt_ord_of_card_lt
-- name    : ConLecheBridge.rank_lt_ord_of_card_lt
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T02:15:54.115122+00:00
-- url     : https://prove2.me/theorems/3682c88a-955a-5c91-8601-f582292e9983
-- title:
--   A small subset of V_κ has small rank (regularity)
-- statement:
--   **A small subset of $V_\kappa$ has small rank (regularity).** The first, regularity input to the Tarski clause. The source's proof of `isTGUniverse_vonNeumann` reduces Tarski's inaccessibility clause — "a subset `y` of `V_ κ` has rank `≤ κ`; if `< κ` it is a member; otherwise its rank is cofinal in `κ`, so by **regularity** `|y| ≥ κ`" (module docstring) — to the fact that a subset of $V_{\kappa.\mathrm{ord}}$ of cardinality $< \kappa$ cannot have rank cofinal in $\kappa$.
--
--   Formalized: if $y \subseteq V_{\kappa.\mathrm{ord}}$ and $\mathrm{card}\ y < \kappa$, then $\mathrm{rank}\ y < \kappa.\mathrm{ord}$.
--
--   **Proof sketch.** Let $e : y \simeq \mathrm{Shrink}\ y$ (`equivShrink`) and index the members of $y$ by the shrunk type; consider $f : \mathrm{Shrink}\ y \to \mathrm{Ordinal}$, $f\ z = \mathrm{rank}\ (e^{-1} z)$. Every member of $y \subseteq V_{\kappa.\mathrm{ord}}$ has rank $< \kappa.\mathrm{ord}$ (`mem_vonNeumann`), so $\bigsqcup z,\ f\ z + 1 < \kappa.\mathrm{ord}$ by cofinality: `Ordinal.iSup_add_one_lt_of_lt_cof` with the hypothesis $\#\alpha < \kappa.\mathrm{ord}.cof$, rewriting $\kappa.\mathrm{ord}.cof = \kappa$ by regularity (`IsRegular.cof_ord`) and $\#\,(\mathrm{Shrink}\ y) = \mathrm{card}\ y < \kappa$. Then $\mathrm{rank}\ y \le \bigsqcup_z\, f\ z + 1$ (`rank_le_iff`: the rank of a set is the least strict upper bound of its members' ranks), and the strict bound gives $\mathrm{rank}\ y < \kappa.\mathrm{ord}$. This is the point where *regularity* of the inaccessible enters the construction — it is the only cardinality argument on the "small" side of the dichotomy.
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L70-L85

import Mathlib
import Definitions.hex_43.hex_e7.Def_conleche_set_theory
import Definitions.hex_45.hex_37.Def_omega_inaccessibles

namespace ConLecheBridge

universe u

open Cardinal Order ZFSet

theorem rank_lt_ord_of_card_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) {y : ZFSet.{u}}
    (hy : y ⊆ V_ κ.ord) (hc : y.card < κ) : y.rank < κ.ord := by sorry

end ConLecheBridge
