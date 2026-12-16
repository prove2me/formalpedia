-- Prove2me | Theorems.hex_30.hex_17.Thm_XYSort_sample_to_buckets
-- name    : XYSort.sample_to_buckets
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:47:46.266553+00:00
-- url     : https://prove2.me/theorems/3017a137-ac74-57b8-ab64-af9f8921d3ba
-- title:
--   From sampled comparisons to short searches for $X+Y$
-- statement:
--   Fix a bound on the arity of real queries. For every sufficiently large $n$ and real lists $X,Y$ of length $n$, take a uniform sample of the prescribed size from the $n^2$ cells and an independent vector of multiscale queries. One can perturb ties consistently with the bounded queries and enumerate the sampled cells in increasing order. The exceptional probability for this first experiment is bounded by
--
--   $$
--   3n^{-9}+n^{-10}.
--   $$
--
--   Outside the exception, the sample buckets have at most $L^5$ cells, where $L$ is the logarithmic parameter in the sampling rule. The comparisons admit a partition into matchings and a gap-ordered list of rows preserving each ranking's violation count. The heavy rows are determined before drawing the independent reduction tape. Except with probability at most $3n^{-9}$ over this second tape, one obtains a family of encoded systems with the reconstruction and search guarantees.
--
--   This gives the simultaneous guarantee needed when the integer model itself depends on the sample.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 4–18, Lemma 3.1, Claim 3.2 and Sections 4–6. The statement records an intermediate step of the formal proof.

import Definitions.hex_3e.hex_05.Def_XYSortCore

namespace XYSort
open Finset Filter Signed Cross
variable {n d M s : ℕ} [NeZero d]
/-- Sections 3–6 with an exact prefix-range interface. The sample and
query probability also covers the adaptively chosen scale lists. This accounts
for dictionary probes and bucket-locating comparisons. The model size bound
uses the shifted solutions and the single pivot determinant. -/
theorem sample_to_buckets (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ X Y : Fin n → ℝ,
      ∃ ε, Perturbation X Y C ε ∧
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤
        3/(n:ℝ)^9 + 1/(n:ℝ)^10 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad →
        (∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5) ∧
        GoodSample x (trueRank X Y) (Lpar n) ∧
        ∃ R : Fin (matchingCount n) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) (E x) y R ∧ AcceptsModel X Y R ∧
          let M := ∑ t, (R t).card
          let a := fun p : Input n => if p.1 then perturbY Y ε p.2 else perturbX X ε p.2
          ∃ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
            (∀ i, 0 < gap P Q a i) ∧ Monotone (gap P Q a) ∧
            (∀ r : Cell n → ℕ, (∑ t, ((R t).filter fun e => r e.2 < r e.1).card) =
              (univ.filter fun i => r (P i) < r (Q i)).card) ∧
            ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
            ∃ B : Finset (RoundTape n),
              (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
              ∀ T ∉ B, ∃ F : Family M, Encoded P Q T D F ∧ SearchGuarantee X Y x (E x) P Q F := by sorry
end XYSort
