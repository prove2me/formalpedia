-- Prove2me | Theorems.hex_34.hex_89.Thm_XYSort_RAM_Request_Sampled_pcol
-- name    : XYSort.RAM.Request.Sampled.pcol
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:52:36.650582+00:00
-- url     : https://prove2.me/theorems/34899ee7-7c11-53ae-a08f-646451c91cc6
-- title:
--   A common denominator for sampled pivot columns on the word RAM
-- statement:
--   In a supported sampled system with at most $n^2$ rows, fix the pivot ordering and the block and column labels. A word program constructs a positive common denominator $d$ and an integer matrix $N$ representing the requested pivot entries. On every active row and every pivot column of its block the corresponding coefficient is
--
--   $$
--   F_{ij}=N_{ij}/d.
--   $$
--
--   The program satisfies the stated bounds on numerator and denominator sizes, preserves the designated input data and runs in $O(n^2)$ steps. This representation allows requests at several precisions to share the same stored arithmetic data.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 9–13 and 21–22, Sections 5.2–5.5 and Appendix A.5. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
set_option maxHeartbeats 1400000 in
theorem Sampled.pcol (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) (ph : Supported S H n U)
    (hm : M≤n^2) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) :
    ∃ t≤PCols.buildFactor S H*n^2, ∃ z, Exec U X Y tape (PCols.build S H) v t z ∧
      PCols.Retain v z ∧ PCols.FrameOut n v z ∧ PCols.Frozen z m₀ q₀ (a₀).q := by sorry
end
end XYSort.RAM.Request
