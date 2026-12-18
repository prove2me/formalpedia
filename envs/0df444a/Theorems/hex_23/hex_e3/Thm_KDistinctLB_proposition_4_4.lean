-- Prove2me | Theorems.hex_23.hex_e3.Thm_KDistinctLB_proposition_4_4
-- name    : KDistinctLB.proposition_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:28.046647+00:00
-- url     : https://prove2.me/theorems/23e34fcb-d7b9-5380-a7fa-6b009cceab61
-- title:
--   Proposition 4.4 — strict versus relaxed Equal Element Problem: $p_{\mathrm{strict}}\le(1+O(n^2/q))\,p_{\mathrm{relaxed}}$
-- statement:
--   For every $c_q>0$ there is $C>0$ such that the following holds whenever $q\ge c_qn^2$. Consider any instance of the Equal Element Problem — types $\mu$ with underlying partitions of $[n]$, a probability distribution $(p_\mu)$ on the types, any responses and correct answers — and any algorithm making $T$ queries. If $p_{\mathrm{strict}}$ and $p_{\mathrm{relaxed}}$ are its average-case success probabilities in the strict version (Definition 4.2) and the relaxed version (Definition 4.3), then
--   $$p_{\mathrm{strict}}\le\Bigl(1+C\frac{n^2}{q}\Bigr)p_{\mathrm{relaxed}} .$$
--   This justifies carrying out the whole analysis in the relaxed model.
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - generalization: the types M are partitions of [n] → the types M carry a map part : M → partitions; reason: an injective map is the paper's setting; the same statement covers highlighted partitions (Section 6), whose underlying partitions repeat
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - generalization: every p_μ > 0, and the strict average case defined (each μ has at most q blocks) → p_μ ≥ 0, and no restriction on the number of blocks; reason: a type with no agreeing string contributes 0 to p_strict (Lean's division by 0), so the inequality holds term by term; for q ≥ n every type has an agreeing string
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 26, Proposition 4.4

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

open Classical

universe u v w

namespace KDistinctLB

/-- **Proposition 4.4** (arXiv:2604.05133v2, p. 26). For every `c_q > 0` there is `C > 0` such
that, whenever `q ≥ c_q n²`, for every instance of the Equal Element Problem (types mapped to
partitions of `[n]`, a probability distribution `(p_μ)` on the types, any responses and correct
answers) and every algorithm making `T` queries,
`p_strict ≤ (1 + C n²/q) p_relaxed`, the average-case success probabilities in the strict
(Definition 4.2) and relaxed (Definition 4.3) versions. -/
theorem proposition_4_4 :
    ∀ cq : ℝ, 0 < cq → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], cq * (n : ℝ) ^ 2 ≤ q →
      ∀ (M : Type u) [Fintype M] (R : Type v) [Fintype R] (W : Type w) [Fintype W]
        [DecidableEq W] (part : M → Setoid (Fin n)) (pM : M → ℝ),
        (∀ μ, 0 ≤ pM μ) → ∑ μ, pM μ = 1 →
        ∀ (correct : M → R → Prop) (A : QueryAlg n q W R) (T : ℕ),
          (strictProblem (q := q) part pM correct).successProb A T ≤
            (1 + C * (n : ℝ) ^ 2 / q) *
              (relaxedProblem (q := q) part pM correct).successProb A T := by sorry

end KDistinctLB
