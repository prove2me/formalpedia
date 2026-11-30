-- Prove2me | Theorems.hex_38.hex_6b.Thm_Turing_MultiTapeTM_inPSPACE_of_computableInTimeAndSpace
-- name    : Turing.MultiTapeTM.inPSPACE_of_computableInTimeAndSpace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:29.693688+00:00
-- url     : https://prove2.me/theorems/386bce9d-5fe4-5b31-9ae4-cbab0b315024
-- title:
--   Polynomial-space multi-tape computation gives PSPACE for multi-stack machines
-- statement:
--   **Polynomial space transfers from multi-tape machines to multi-stack machines.**
--
--   Let $f:\alpha\to\{0,1\}$ be computed, with respect to an injective binary encoding $\mathrm{enc}:\alpha\hookrightarrow\{0,1\}^*$, by a deterministic binary multi-tape Turing machine with finitely many states (Cslib's `ComputableInTimeAndSpace`) within some time bound $t$ and work-space bound $s$, where $s(a)$ is bounded by a polynomial in $|\mathrm{enc}(a)|$. Let $P$ be a predicate on $\alpha$ with $f(a)=1 \iff P(a)$ for all $a$. Then $P$ is in PSPACE in the sense of `OptimalQueuingComplexity.Restless.InPSPACE`: some Mathlib multi-stack machine (`FinTM2`) halts on every input $\mathrm{enc}(a)$ with the single output bit $[f(a)]$, and a polynomial $p$ satisfies
--
--   $$\sum_{k} |\mathrm{stack}_k(c)| \le p(|\mathrm{enc}(a)|)$$
--
--   for every configuration $c$ reachable from the initial configuration on $\mathrm{enc}(a)$.
--
--   No time bound is required: the running time may be exponential. This is the space half of the simulation of multi-tape machines by stack machines (each work tape is kept as two stacks, the cells left and right of the head, so the stored cells are exactly the visited ones), and it lets any polynomial-space algorithm built with the Cslib/Complexitylib combinators (e.g. `iterateWhile`) be transferred to the platform's PSPACE definition.
--
--   **Formalization Note** The space of the multi-tape machine counts visited work-tape cells; the stack bound obtained is $|\mathrm{enc}(a)| + s(a) + 1$ plus a constant at every reachable configuration.
-- source:
--   Space half of the reverse compiler in cslib-frontier (Erik Demaine), ToTM2.reachable_stack_bound / exists_tm2Computable_bool; platform time-only bridge Turing.MultiTapeTM.computableInPolyTime_to_tm2 (84af254d). Used for Arc Kayles ∈ PSPACE (Bonnet, STOC 2027 #192, proof of Theorem 1, p.5).

import Definitions.hex_3c.hex_01.Def_OptimalQueuingComplexity_Restless_PSPACEComplete
import Definitions.hex_d8.hex_5d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_ResourceBounds_Polynomial
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic

theorem Turing.MultiTapeTM.inPSPACE_of_computableInTimeAndSpace {α : Type} {encIn : α ↪ List Bool}
    {f : α → Bool} {t s : α → ℕ} {P : α → Prop}
    (h : Turing.MultiTapeTM.ComputableInTimeAndSpace f encIn Turing.MultiTapeTM.encBool t s)
    (hs : Turing.MultiTapeTM.PolyBounded (fun a => (encIn a).length) s)
    (hP : ∀ a, f a = true ↔ P a) :
    OptimalQueuingComplexity.Restless.InPSPACE (fun a => encIn a) P := by sorry
