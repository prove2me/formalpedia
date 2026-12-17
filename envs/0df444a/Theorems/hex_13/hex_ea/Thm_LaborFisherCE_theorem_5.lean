-- Prove2me | Theorems.hex_13.hex_ea.Thm_LaborFisherCE_theorem_5
-- name    : LaborFisherCE.theorem_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:50:31.198486+00:00
-- url     : https://prove2.me/theorems/13eac2ea-55d7-5262-813f-0789ba4f4c20
-- title:
--   Theorem 5 — an exact CE is computable in polynomial time by solving a rounded LP and the truncation-and-extraction procedure
-- statement:
--   There is a function $f$ on bit strings with the following two properties. First, $f$ is computable by a Turing machine in a number of steps polynomial in the input length. Second, for every instance — natural-number $v,c$, rational $B,E$, satisfying the standing assumptions and Assumption 1 — $f$ maps the encoding of the instance to the encoding of rational prices $p$ and spending/earning $(b,e)$ such that:
--   * $(p,b,e)$ is an output of the truncation-and-extraction procedure of p. 17: $(b,e)$ is optimal for the rounded (Labor Market LP), and $p$ solves system (19) with the original data along paths of a connected rounded MBB/MPB graph;
--   * $(p,\,b/p,\,e/p)$ is an exact competitive equilibrium of the instance.
--
--   Differences from the source:
--   - reading: utility data of the labor market (Section 5.2; integers in the proof of Lemma 10, PDF 35) → v, c natural numbers; B, E rationals; reason: the procedure's correctness proof (Claim 7, Lemma 10) uses integer v, c and D ≥ 1; budgets and earning requirements enter only the flow constraints
--   - reading: we can compute an exact CE … the procedure can be done in polynomial time → ∃ f : List Bool → List Bool with Nonempty (Turing.TM2ComputableInPolyTime id id f) mapping I.encode to encodeOutput p b e; reason: polynomial time in the bit length of the instance, on Mathlib's Turing machines; the encoding (Elias-gamma integers, rationals as numerator/denominator) is within a constant factor of the standard binary length
--   - reading: via solving a rounded LP and a truncation-and-extraction procedure (steps 1–6, p. 17) → the output satisfies IntInstance.TEOutput; steps 3–4 (component scaling, normalization) are described by the properties of their result (Lemma 7): p̃ > 0, Σ p̃ = 1, (b, e) on rounded MBB/MPB edges, connected G̃(p̃); reason: the extraction (Lemma 8, Claims 6–8, Lemma 10) uses only these properties of p̃
--   - reading: encode the LP up to L decimal bits → log v, log c rounded down to ⌈L⌉ binary digits; reason: the proof of Claim 4 rounds down with |log ṽ − log v| ≤ 2^{−L} (PDF 33)
--   - encoding: the k-th task as representative → r : Fin k with r + 1 = k; reason: 0-based indexing
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 5, p. 17

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_19.hex_58.Def_LaborFisherCE_TruncationExtraction

/-!
# Theorem 5 — an exact CE via a rounded LP and truncation-and-extraction, in polynomial time

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 5, p. 17 (proofs:
Appendix F.2–F.4, pp. 33–35).

"We can compute an exact CE of the labor market via solving a rounded LP and a truncation-and-
extraction procedure. The procedure can be done in polynomial time."

**Formalization Note.**
* Instances (Section 5.2): natural-number unit utilities and disutilities, rational budgets and
  earning requirements (the proof of Lemma 10, p. 35, uses integer `v`; `D ≥ 1`), satisfying the
  standing assumptions and Assumption 1 (`IntInstance.Valid`).
* "Via a rounded LP and truncation-and-extraction": the output is a possible output of the
  procedure of p. 17 (`IntInstance.TEOutput`: rounded LP optimum `(b, e)`; adjusted connected
  rounded price `p̃`; `p` from the linear system (19) with the original data).
* "Exact CE": `(p, b/p, e/p)` is a competitive equilibrium of the original instance.
* "Polynomial time": a single function `f` on bit strings, computable by a Mathlib Turing
  machine (`Turing.TM2ComputableInPolyTime`, bit alphabet) within a polynomial number of steps in
  the input length, maps the encoding `I.encode` of every valid instance to the encoding
  `encodeOutput p b e` of rational `(p, b, e)` with the two properties above.
-/

namespace LaborFisherCE

/-- **Theorem 5** (arXiv:2606.15060v1, p. 17): there is a polynomial-time computable map on
encodings that sends every valid integer instance to rational prices `p` and spending/earning
`(b, e)` that are an output of the rounded-LP truncation-and-extraction procedure and such that
`(p, b/p, e/p)` is an exact competitive equilibrium of the instance. -/
theorem theorem_5 :
    ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w)
        (fun w : List Bool => w) f) ∧
      ∀ (n m k : ℕ) (I : IntInstance n m k), I.Valid →
        ∃ (p : Fin k → ℚ) (b : Fin n → Fin k → ℚ) (e : Fin m → Fin k → ℚ),
          f I.encode = encodeOutput p b e ∧
          I.TEOutput (fun ℓ => (p ℓ : ℝ)) (fun i ℓ => (b i ℓ : ℝ)) (fun j ℓ => (e j ℓ : ℝ)) ∧
          I.toLinear.IsCE (fun ℓ => (p ℓ : ℝ)) (fun i ℓ => (b i ℓ : ℝ) / (p ℓ : ℝ))
            (fun j ℓ => (e j ℓ : ℝ) / (p ℓ : ℝ)) := by sorry

end LaborFisherCE
