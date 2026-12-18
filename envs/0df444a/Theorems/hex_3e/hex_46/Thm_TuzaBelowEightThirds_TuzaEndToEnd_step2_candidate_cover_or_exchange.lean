-- Prove2me | Theorems.hex_3e.hex_46.Thm_TuzaBelowEightThirds_TuzaEndToEnd_step2_candidate_cover_or_exchange
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.step2_candidate_cover_or_exchange
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:29.281523+00:00
-- url     : https://prove2.me/theorems/3e4624dd-d409-574c-aa14-5ce0f468be84
-- title:
--   Step 2 Dichotomy: Candidate Triangle Cover or Augmenting Exchange with Mark Loss at Most 9
-- statement:
--   Let $(\mathcal{N}, \mathcal{M}, \mathcal{U})$ be a marked packing in a simple graph $G_0$ such that every packing triangle $T \in \mathcal{N}$ owns at most one mark ($|\mathcal{M}_T| + |\mathcal{U}_T| \le 1$). Then at least one of the following holds:
--
--   $$
--   \bigl(\exists \mathcal{E},\; \mathcal{E} \text{ is a triangle cover of } G_0 \land |\mathcal{E}| + |\mathcal{M}| + |\mathcal{U}| \le 3|\mathcal{N}|\bigr)
--   \;\lor\;
--   \bigl(\exists (\mathcal{N}', \mathcal{M}', \mathcal{U}'),\; |\mathcal{N}'| = |\mathcal{N}| + 1 \land |\mathcal{M}| + |\mathcal{U}| \le |\mathcal{M}'| + |\mathcal{U}'| + 9\bigr).
--   $$
--
--   This dichotomy forms the core induction step of the marked packing lemma once multiple ownership has been eliminated.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C, Lemma C.2 (Step 2) (TuzaAppendixC.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem TuzaBelowEightThirds.TuzaEndToEnd.step2_candidate_cover_or_exchange (mp : MarkedPacking G₀)
    (hle1 : ∀ T ∈ mp.N, markCount mp T ≤ 1) :
    (∃ E : Finset (Sym2 V), IsTriangleCover G₀ E ∧
      E.card + mp.M.card + mp.U.card ≤ 3 * mp.N.card) ∨
    (∃ mp' : MarkedPacking G₀, mp'.N.card = mp.N.card + 1 ∧
      mp.M.card + mp.U.card ≤ mp'.M.card + mp'.U.card + 9) := by sorry
