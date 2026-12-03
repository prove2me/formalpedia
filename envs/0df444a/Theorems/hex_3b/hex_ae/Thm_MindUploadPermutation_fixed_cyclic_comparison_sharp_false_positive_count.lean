-- Prove2me | Theorems.hex_3b.hex_ae.Thm_MindUploadPermutation_fixed_cyclic_comparison_sharp_false_positive_count
-- name    : MindUploadPermutation.fixed_cyclic_comparison_sharp_false_positive_count
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T02:34:10.073001+00:00
-- url     : https://prove2.me/theorems/3bae51ae-854d-5a69-974e-0f69d47486fd
-- title:
--   Sharp failure of the plus-one permutation p-value with a fixed cyclic comparison
-- statement:
--   Let the null assignment be uniform on the states $0,\ldots,n-1$ of a cyclic group, with $n>0$. For an arbitrary natural-valued statistic $T$, compare the observed state $i$ only with its deterministic cyclic successor $i+1\pmod n$. Count ties in the upper tail. With one comparison, the site's $(b+1)/(B+1)$ rule rejects at level $1/2$ exactly when $T(i+1\pmod n)<T(i)$.
--
--   What is the largest possible number of null assignments on which this rule rejects? Show that it is exactly $n-1$, i.e. the worst-case false-positive probability is
--   $$\frac{n-1}{n}.$$
--
--   This isolates a finite failure mode: invariance of the null under the allowed group does not make this fixed sampling scheme valid. It does not contradict validity with adequately randomized reference scores.
-- source:
--   mind-upload.com, Validation protocol step 6 (Randomly sampling assignments), https://mind-upload.com/validation.html#protocol ; related analysis: Hemerik and Goeman (2018), Exact testing with random permutations, §§3.2–3.4, https://doi.org/10.1007/s11749-017-0571-1 . The sharp fixed-cycle example is a new specialization, not a quoted theorem.

import Mathlib.Data.Finset.Max

namespace MindUploadPermutation
theorem fixed_cyclic_comparison_sharp_false_positive_count
    (n : Nat) (hn : 0 < n) :
    let rejects : (Nat → Nat) → Finset Nat := fun score =>
      (Finset.range n).filter (fun i => score ((i + 1) % n) < score i)
    (∀ score, (rejects score).card ≤ n - 1) ∧
      ∃ score, (rejects score).card = n - 1 := by sorry
end MindUploadPermutation
