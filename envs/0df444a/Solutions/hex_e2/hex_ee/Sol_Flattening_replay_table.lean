-- Prove2me | solution 1 for Flattening.replay_table
-- status  : ACCEPTED   (prove)
-- author  : @zangetsu
-- created : 2026-12-18T02:22:31.789804+00:00
-- url     : https://prove2.me/submissions/c67ffe32-cd53-44a1-a1b7-f20d2d10d2f8

-- Generated from Flattening.lean: solution for Flattening.replay_table by skeleton subtraction
-- (Def-material, def-embedded, and other Node spans deleted; 6 inline helper(s) kept).
-- Target hoisted out of its namespace as top-level `solution` with 'open Flattening in'.
import Mathlib.Tactic
import Definitions.hex_5d.hex_08.Def_Flattening
import Theorems.hex_0b.hex_06.Thm_Flattening_mem_pathsL_length

/-!
# Flattening - THE FLATTENING LEMMA: POLY ENVELOPE + POLY PATH COUNT => ADAPTIVITY IS NOT LOAD-BEARING

THE ONE QUESTION: when is a reduction's ADAPTIVITY load-bearing? The answer this
file kernel-checks: if the query ENVELOPE is small (polynomial) and the number of
answer PATHS is small (polynomial), then there is a NONADAPTIVE reduction with
the SAME OUTPUT on every path - the adaptive schedule can be flattened, and the
flattening asks at most one query per reachable history.

THE FIGURES (the corridor's voice): the adaptive-schedule room at Run 1475 wrote
a concrete schedule and REFUSED it by this lemma. The refusal is the point: a
schedule that asks its next query only after seeing an answer is a tree of
answer paths; if the tree is small and every query ever asked lies in a small
envelope, then asking the WHOLE envelope up front - nonadaptively - and
replaying the adaptive run offline on the recorded answers reproduces the
adaptive output EXACTLY. The adaptivity bought nothing the envelope did not
already pay for.

WHAT THIS FILE IS: a fully finite, self-contained toy model in the corridor's
style (`TwoCurrencies`, `HillAssemblySpec`): every run is a decidable recursion
with explicit fuel, the main theorems hold for ARBITRARY types `Q A B` with an
explicit finite answer alphabet `as : List A`, and the toy facts are closed by
`decide`.

THE ENVELOPE IS A LIST, NOT A SET (no `eraseDups`): `envelopeL` records every
query asked along every reachable history, WITH REPETITION. That is the honest
object a flattening schedule asks, and its length is the query count the lemma
bounds; the number of DISTINCT queries is at most that length. Nothing is
deduplicated.

WHAT IS PROVED (exactly what the file contains).
- THE MODEL: an oracle `O : Q → A`; an adaptive strategy (`next : List A →
  Option Q` reads the answer history, `out : List A → B` reads the final one);
  the adaptive RUN by recursion (with fuel); its OUTPUT.
- THE REPLAY: `replay` runs the strategy against a PARTIAL answer table
  `Q → Option A`, stuck exactly when the table does not know the next query.
  `replay_full`: against the full table `fun q => some (O q)` the replay IS the
  adaptive run - every history, every fuel. This needs no envelope at all.
- THE ENVELOPE AND THE PATH COUNT: `pathsL as i` is the list of answer
  histories of exactly `i` steps over the answer alphabet `as`; `treeL as n` is
  every reachable history of `≤ n` steps (THE PATH COUNT is its length, and it
  is duplicate-free - `treeL_nodup`); `envelopeL as n` is every query asked from
  a reachable history (THE ENVELOPE). Every history at depth `i` has length `i`;
  extending a reachable history along an asked query stays reachable.
- THE FLATTENING THEOREM: for every oracle `O`, if a fixed query list `L` covers
  the envelope then the flattened run - ask `L` nonadaptively, replay offline -
  returns `some` of the adaptive output (`flattening_of_covers`); in particular
  with `L` the envelope itself (`flattening`). The query list is a function of
  `L` alone, never of the oracle's answers (`queryPhase_nonadaptive`).
- THE ARITHMETIC: the flattened query count is `|envelopeL|`; it is at most the
  path count `|treeL|` (one query per history), which is at most the path count
  times the per-path query bound `n + 1`, and at most `sum_{i ≤ n} |as|^i`.
- THE TOY: `Q = Fin 3`, `A = Bool`, a three-query strategy whose envelope is
  `[0, 1, 2]` and whose tree has seven distinct histories; the adaptive and
  flattened runs are exhibited for two oracles and the equality checked by
  `decide`.

WHAT IS NOT PROVED (named, never claimed): nothing here is asymptotic, nothing
here is a claim about a real reduction, a machine model, or P vs NP. The real
lemma speaks of a POLYNOMIAL envelope and a POLYNOMIAL path count as functions
of an input length; here both are literally finite lists at a fixed fuel `n`,
and the "polynomial" reading is the arithmetic of Section 4, not a complexity
class. The real reduction queries an infinite oracle; here the answer alphabet
is the finite list `as` (assumed to cover `A`). The proof SHAPE - replay on
recorded answers, no classical choice - is what is certified.

THE HONEST SCOPE: the flattening is an identity of OUTPUTS, not of costs; the
flattened schedule asks every envelope query even on the paths that needed two.
That is the price the lemma names, and it is bounded by the path count times the
per-path bound. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace Flattening

/-! ### 0. THE MODEL: ORACLES, ADAPTIVE STRATEGIES, RUNS -/

variable {Q A B : Type}















/-! ### 1. THE NONADAPTIVE QUERY PHASE AND THE FLATTENED RUN

The flattened reduction has two halves: a NONADAPTIVE query phase (ask every
query of a fixed list, in order, record the answers) and the offline replay.
The query list is the input - no answer ever influences a later query. -/

variable [DecidableEq Q]













/-! ### 2. THE ANSWER TREE AND THE ENVELOPE

`as : List A` is the answer alphabet (a finite list covering `A`). `pathsL as i`:
the answer histories of exactly `i` steps. `treeL as n`: every reachable history
of at most `n` steps - its length is THE PATH COUNT. `envelopeL as n`: every
query asked from a history in the tree - THE ENVELOPE, with repetition. -/











/-- The one-step unfolding of `pathsL`. -/
theorem pathsL_succ (s : Adaptive Q A B) (as : List A) (i : Nat) :
    pathsL s as (Nat.succ i) = (pathsL s as i).flatMap (stepL s as) := rfl



/-- If the strategy asks `q` at `h`, its successors are every answer appended. -/
theorem stepL_eq {s : Adaptive Q A B} {as : List A} {h : List A} {q : Q}
    (hq : s.next h = some q) : stepL s as h = as.map (fun a => h ++ [a]) := by
  simp [stepL, hq]



/-- **STAYING REACHABLE:** if the strategy asks `q` at a reachable history, then
appending ANY answer of the alphabet keeps the history reachable one depth
deeper. -/
theorem pathsL_step {s : Adaptive Q A B} {as : List A} {i : Nat} {h : List A}
    (hh : h ∈ pathsL s as i) {q : Q} (hq : s.next h = some q) {a : A} (ha : a ∈ as) :
    h ++ [a] ∈ pathsL s as (i + 1) := by
  rw [pathsL_succ]
  exact List.mem_flatMap.mpr ⟨h, hh, by
    rw [stepL_eq hq]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- Membership in the tree: reachable at some depth `i ≤ n`. -/
theorem mem_treeL {s : Adaptive Q A B} {as : List A} {n : Nat} {h : List A} :
    h ∈ treeL s as n ↔ ∃ i, i ≤ n ∧ h ∈ pathsL s as i := by
  constructor
  · intro hh
    obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hh
    exact ⟨i, by have := List.mem_range.mp hi; omega, hp⟩
  · rintro ⟨i, hi, hp⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hp⟩



/-- A reachable history is a depth-`h.length` path. -/
theorem mem_treeL_paths {s : Adaptive Q A B} {as : List A} {n : Nat} {h : List A}
    (hh : h ∈ treeL s as n) : h ∈ pathsL s as h.length := by
  obtain ⟨i, hi, hp⟩ := mem_treeL.mp hh
  have hlen : h.length = i := mem_pathsL_length s as hp
  rwa [hlen]

/-- Depths embed in the tree. -/
theorem pathsL_subset_tree {s : Adaptive Q A B} {as : List A} {i n : Nat} (hi : i ≤ n) :
    pathsL s as i ⊆ treeL s as n := fun _ hh => mem_treeL.mpr ⟨i, hi, hh⟩





/-! ### 3. THE FLATTENING THEOREM -/

end Flattening

variable {Q A B : Type}
variable [DecidableEq Q]

open Flattening in
/-- **THE KEY INEQUALITY OF THE REPLAY:** if the query list `L` covers the
envelope, then replaying against the table built from `L` is the adaptive run -
for every history in the tree and every fuel that stays inside it. -/
theorem solution (s : Adaptive Q A B) (O : Oracle Q A) (as : List A) (L : List Q)
    (n : Nat) (hcover : ∀ h ∈ treeL s as n, ∀ q, s.next h = some q → q ∈ L)
    (has : ∀ a : A, a ∈ as) :
    ∀ (i : Nat) (h : List A), h ∈ treeL s as n → h.length + i ≤ n →
      replay s (table O L) i h = some (runFrom s O i h) := by
  intro i
  induction i with
  | zero => intro h _ _; rfl
  | succ i ih =>
    intro h hmem hlen
    simp only [replay, runFrom]
    cases hq : s.next h with
    | none => rfl
    | some q =>
      have hqL : q ∈ L := hcover h hmem q hq
      have hT : table O L q = some (O q) := by simp [table, hqL]
      simp only [hT]
      apply ih
      · have hp : h ∈ pathsL s as h.length := mem_treeL_paths hmem
        exact pathsL_subset_tree (by omega) (pathsL_step hp hq (has (O q)))
      · simp only [List.length_append, List.length_singleton]
        omega







/-! ### 4. THE PATH-COUNT / ENVELOPE ARITHMETIC

The flattened query count is `|envelopeL|`. The envelope is at most the tree (one
query per history), the tree is at most the path count times the per-path bound
`n + 1`, and at most the geometric sum `sum_{i ≤ n} |as|^i`. -/























/-! ### 4b. THE PATH COUNT IS A COUNT: `treeL` is duplicate-free -/















/-! ### 5. THE TOY: `Q = Fin 3`, `A = Bool`, an adaptive strategy whose envelope
is `[0, 1, 2]` and whose tree has seven distinct histories - the adaptive and
flattened runs exhibited, the equality checked by `decide`. -/

namespace Toy













































end Toy

/-! ### 6. THE NAMED GAPS (remarks - never claimed)

(a) THE ASYMPTOTICS: the real lemma speaks of polynomial envelope and
    polynomial path count as functions of an input length. Here both are
    literal finite lists at a fixed fuel `n`, and the "polynomial" reading is
    the arithmetic of Section 4 (`|envelope| ≤ sum |as|^i`), not a complexity
    class.
(b) THE INFINITE ORACLE: the real reduction queries an infinite oracle; here
    the answer alphabet is the finite list `as` (assumed to cover `A`). The
    flattening identity itself is proved for an arbitrary oracle `O : Q → A`.
(c) THE ENVELOPE IS A LIST: `envelopeL` keeps repetitions (no `eraseDups`), so
    its length bounds the number of DISTINCT queries from above; `toy_envelope`
    shows the toy's envelope is exactly `[0, 1, 2]`, no repetition.
(d) THE OUTPUT IDENTITY IS NOT A COST IDENTITY: the flattened run asks every
    envelope query; the adaptive run may ask fewer. The outputs agree, the
    query counts need not (`toy_overhead`).
(e) THE TWO-GRADE DISCIPLINE: no theorem here claims P = NP, P != NP, or
    anything about a real reduction's complexity. The formal grade stays open;
    this file certifies the SHAPE of the flattening argument.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: everything here is finite/definitional and constructive - the
corridor's clean standard [propext, Quot.sound] or cleaner, 0 sorryAx, no
Classical.choice. -/



