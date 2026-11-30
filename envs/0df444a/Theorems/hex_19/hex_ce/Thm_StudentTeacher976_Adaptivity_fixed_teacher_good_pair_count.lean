-- Prove2me | Theorems.hex_19.hex_ce.Thm_StudentTeacher976_Adaptivity_fixed_teacher_good_pair_count
-- name    : StudentTeacher976.Adaptivity.fixed_teacher_good_pair_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:02:32.230143+00:00
-- url     : https://prove2.me/theorems/19cebc17-f88a-50e6-97d1-c59bc404c143
-- title:
--   Exact number of good vertices in a fixed-teacher tuple run
-- statement:
--   Let $W$ be a witness presentation, and let $V$ be a set of $k$ positive $n$-bit inputs. Let $f$ be a tuple student with the prescribed $(n,k,q)$ shape for a positive query count $q$. Run the source's fixed teacher against the normalization of $f$ on the sorted tuple $X$ of $V$, stopping after at most $k$ rounds. Let $T$ be its list of nonterminal replies.
--
--   Then the indices in $T$ are pairwise distinct, and the number of vertices of $V$ giving good pairs is exactly
--
--   $$
--   \bigl|\{x\in V:(V\setminus\{x\},x)\text{ is good}\}\bigr|
--   =k-|T|.
--   $$
--
--   Goodness refers to the actual fixed-teacher run from the published operational definition. No student-winning, uniform-computation, hardness, or strict trace-length hypothesis is assumed for this equality.
--
--   This refines the counting argument behind Claim3.1. When the separate winning-game theorem gives $|T|<k$, the exact equality yields a nonempty set of good vertices. The distinctness assertion records that each new teacher reply supplies a coordinate not named by any previous reply.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, normalization retaining every teacher-supplied witness, fixed-teacher strategy, and proof of Claim3.1. Derived exact-count refinement: retained witnesses prevent repeated coordinates, and good vertices are precisely vertices absent from the actual trace.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity
attribute [local instance] Classical.propDecidable

theorem StudentTeacher976.Adaptivity.fixed_teacher_good_pair_count {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (V : Finset Word)
    (hV : ∀x∈V,x∈positiveInputs W n) (hcard : V.card=k) :
    ((fixedTrace W f q (V.sort (·≤·)) k).map Prod.fst).Nodup ∧
    (V.filter fun x=>GoodPair W n k q f (V.erase x) x).card=
      k-(fixedTrace W f q (V.sort (·≤·)) k).length := by sorry
