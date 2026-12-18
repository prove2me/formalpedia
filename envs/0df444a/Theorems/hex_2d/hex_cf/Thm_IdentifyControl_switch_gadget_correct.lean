-- Prove2me | Theorems.hex_2d.hex_cf.Thm_IdentifyControl_switch_gadget_correct
-- name    : IdentifyControl.switch_gadget_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:30:21.293689+00:00
-- url     : https://prove2.me/theorems/2dcfca61-f5d8-5ca0-b947-ada38323ae08
-- title:
--   Correctness of the switch-gadget reduction (Theorem C.4)
-- statement:
--   This is the correctness of the switch-gadget reduction in the proof of Theorem C.4: identification with forbidden pairs reduces to identification of plain $s'$-$t'$-paths.
--
--   Let $D = (V, E)$ be a finite digraph with nodes $s \neq t$, and let $\{e_j, e'_j\}$ for $j = 1, \dots, r$ be forbidden pairs. Assume that the $2r$ arcs $e_1, \dots, e_r, e'_1, \dots, e'_r$ are pairwise distinct. Let $\bar E \subseteq E$ with $e'_j \in \bar E$ for all $j$, and let $k \in \mathbb N$.
--
--   Write $\mathcal P_{\mathcal F}$ for the set of $s$-$t$-paths of $D$ that contain no forbidden pair. Let $(D', s', t', \bar E')$ be the switch-gadget instance (Figs. 4 and 5 of the source), and let $\mathcal P'$ be the set of $s'$-$t'$-paths of $D'$.
--
--   1. There is $S' \subseteq E'$ with $|S'| \le k$ such that $S' \cup \bar E'$ is identifying for $\{\mathbf 1_P : P \in \mathcal P'\}$ if and only if there is $S \subseteq E$ with $|S| \le k$ such that $S \cup \bar E$ is identifying for $\{\mathbf 1_P : P \in \mathcal P_{\mathcal F}\}$.
--   2. If every arc of $D$ lies on some path in $\mathcal P_{\mathcal F}$, and $\mathcal P_{\mathcal F} \neq \emptyset$, then every arc of $\bar E'$ lies on some $s'$-$t'$-path of $D'$.
--
--   Part 1 is the reduction of Theorem C.4. Part 2 is the restriction "for each $e \in \bar E'$ there is $P \in \mathcal P'$ with $e \in P$" under which the source states Theorem C.4 and from which Theorem 4.11 is derived.
--
--   **Formalization Note** The pairs are given by two maps `a b : Fin r → E` with $e_j$ = `a j` and $e'_j$ = `b j`. Distinctness of the $2r$ arcs is the injectivity of `pa a b`. Valid paths are `IsValidPath` for the family `Fp a b` of pairs.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.4 (Lemmas C.5-C.8 and the final argument), pp. 24-27 (PDF 25-28)

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_2f.hex_56.Def_IdentifyControl_SwitchGadget

set_option autoImplicit false

namespace IdentifyControl

open SwitchGadget

theorem switch_gadget_correct {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E) (Ebar : Finset E) (k : ℕ)
    (hst : s ≠ t) (hinj : ∀ j p j' p', pa a b j p = pa a b j' p' → j = j' ∧ p = p')
    (hbE : ∀ j, b j ∈ Ebar) :
    ((∃ S' : Finset (A4 E r), S'.card ≤ k ∧
        IsIdentifying ((D4 D s t a b).Xpath .src .snk) (S' ∪ Eb4 a b Ebar)) ↔
      (∃ S : Finset E, S.card ≤ k ∧ IsIdentifying (D.XvalidPath s t (Fp a b)) (S ∪ Ebar))) ∧
    ((∀ e, ∃ R, D.IsValidPath s t (Fp a b) R ∧ e ∈ R) → (∃ R, D.IsValidPath s t (Fp a b) R) →
      ∀ x ∈ Eb4 a b Ebar, ∃ P, (D4 D s t a b).IsPath .src .snk P ∧ x ∈ P) := by sorry

end IdentifyControl
