-- Prove2me | Theorems.hex_39.hex_0f.Thm_ConLecheBridge_card_vonNeumann_ord
-- name    : ConLecheBridge.card_vonNeumann_ord
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T02:29:29.17103+00:00
-- url     : https://prove2.me/theorems/390f2464-6454-5599-a1ae-4b5feb6d5579
-- title:
--   |V_κ| = κ for κ inaccessible
-- statement:
--   **$|V_\kappa| = \kappa$ for $\kappa$ inaccessible.** The computation that makes the Tarski clause's dichotomy a genuine dichotomy: the ambient universe $V_{\kappa.\mathrm{ord}}$ has cardinality exactly $\kappa$, so a subset of it either is "small" (a member, by the rank computation) or already has the universe's own cardinality. In the source's words: "since $|V_\kappa| = \beth_\kappa = \kappa$ by **strong limitness** (`card_vonNeumann_ord`), $|y| = |V_\kappa|$" (module docstring).
--
--   Formalized: $\mathrm{card}\ (V_{\kappa.\mathrm{ord}}) = \kappa$ for $\kappa$ inaccessible.
--
--   **Proof sketch.** Mathlib computes $\mathrm{card}\ (V_o) = \mathrm{preBeth}\ o$ for every ordinal (`card_vonNeumann`); so the goal is $\mathrm{preBeth}\ \kappa.\mathrm{ord} = \kappa$. One inclusion is Mathlib's general $\kappa \le \mathrm{preBeth}\ \kappa.\mathrm{ord}$ (`le_preBeth_ord`); the other rewrites $\mathrm{preBeth}\ \kappa.\mathrm{ord}$ at the limit — $\kappa.\mathrm{ord}$ is a successor limit because $\aleph_0 \le \kappa$ (`isSuccLimit_ord`, from `IsInaccessible.aleph0_lt`) — as $\bigsqcup_{b \in Iio\ \kappa.\mathrm{ord}} \mathrm{preBeth}\ b$, and each summand is $< \kappa$ by the strong-limit lemma `preBeth_lt_of_lt_ord` of milestone 2, so the supremum is $\le \kappa$ (`ciSup_le'`). The proof of `preBeth_lt_of_lt_ord`'s use of *both* inaccessibility properties funnels into this single equality: $|V_\kappa| = \kappa$ is the slogan form of "$\kappa$ is a strong limit regular cardinal".
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L101-L110

import Mathlib
import Definitions.hex_43.hex_e7.Def_conleche_set_theory
import Definitions.hex_45.hex_37.Def_omega_inaccessibles

namespace ConLecheBridge

universe u

open Cardinal Order ZFSet

theorem card_vonNeumann_ord {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    card (V_ κ.ord) = κ := by sorry

end ConLecheBridge
