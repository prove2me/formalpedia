-- Prove2me | Theorems.hex_35.hex_f9.Thm_IdentifyControl_subdivide_correct
-- name    : IdentifyControl.subdivide_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:51:56.287596+00:00
-- url     : https://prove2.me/theorems/35f9ccc1-b60d-5cee-9678-9468fab09068
-- title:
--   Subdividing arcs makes forbidden pairs disjoint (proof of Theorem C.4)
-- statement:
--   Subdividing arcs makes the forbidden pairs pairwise disjoint without changing the identification problem. This is the step "we can ensure this property by subdividing edges that appear in multiple pairs" in the proof of Theorem C.4.
--
--   Let $D = (V, E)$ be a finite digraph with nodes $s \neq t$, let $(x_0, y_0), \dots, (x_{r-1}, y_{r-1})$ be forbidden pairs of arcs, let $\bar E \subseteq E$, and let $k \in \mathbb N$. Let $D^{(2r)}$ be the digraph obtained by replacing every arc $e$ by a path of $2r + 1$ pieces $(e, 0), \dots, (e, 2r)$. Its forbidden pairs are $\{a_j, b_j\}$ with
--   $$
--   a_j = (x_j, 2j + 1), \qquad b_j = (y_j, 2j + 2),
--   $$
--   and its prescribed arcs are all pieces of arcs in $\bar E$. Then:
--
--   1. there is a set $S''$ of at most $k$ pieces such that $S''$ together with the prescribed pieces is identifying for the incidence vectors of the valid $s$-$t$-paths of $D^{(2r)}$, if and only if there is $S \subseteq E$ with $|S| \le k$ such that $S \cup \bar E$ is identifying for the incidence vectors of the valid $s$-$t$-paths of $D$;
--   2. if every arc of $D$ lies on a valid $s$-$t$-path, then every piece lies on a valid $s$-$t$-path of $D^{(2r)}$;
--   3. the $2r$ arcs $a_0, b_0, \dots, a_{r-1}, b_{r-1}$ are pairwise distinct.
--
--   Together with Theorem C.2 (three copies) and the switch-gadget construction, this gives the reduction of Theorem C.4. The switch gadgets require pairwise disjoint pairs, and part 3 provides them.
--
--   **Formalization Note** The forbidden pairs of $D$ are the family `FpL L` of a list `L`. Those of $D^{(2r)}$ are `Fp (pa1 L) (pa2 L)`, in the form used by the switch-gadget construction, and `pa (pa1 L) (pa2 L) j p` is $a_j$ for `p = false` and $b_j$ for `p = true`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.4, p. 24 (PDF 25): 'Without loss of generality, we can further assume that F ∩ F' = ∅ for F, F' ∈ F (we can ensure this property by subdividing edges that appear in multiple pairs of F)'

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_2f.hex_56.Def_IdentifyControl_SwitchGadget
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies
import Definitions.hex_85.hex_03.Def_IdentifyControl_Subdivide

set_option autoImplicit false

namespace IdentifyControl

open Subdivide SwitchGadget ThreeCopies

theorem subdivide_correct {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (s t : V) (L : List (E × E)) (Ebar : Finset E) (k : ℕ) (hst : s ≠ t) :
    ((∃ S'' : Finset (E × Fin (2 * L.length + 1)), S''.card ≤ k ∧
        IsIdentifying ((Dsub D (2 * L.length)).XvalidPath (.inl s) (.inl t) (Fp (pa1 L) (pa2 L)))
          (S'' ∪ EbSub Ebar)) ↔
      (∃ S : Finset E, S.card ≤ k ∧ IsIdentifying (D.XvalidPath s t (FpL L)) (S ∪ Ebar))) ∧
    ((∀ e, ∃ P, D.IsValidPath s t (FpL L) P ∧ e ∈ P) →
      ∀ x, ∃ R, (Dsub D (2 * L.length)).IsValidPath (.inl s) (.inl t) (Fp (pa1 L) (pa2 L)) R ∧ x ∈ R) ∧
    (∀ j p j' p', pa (pa1 L) (pa2 L) j p = pa (pa1 L) (pa2 L) j' p' → j = j' ∧ p = p') := by sorry

end IdentifyControl
