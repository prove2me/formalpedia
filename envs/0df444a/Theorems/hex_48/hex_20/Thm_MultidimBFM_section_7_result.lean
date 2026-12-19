-- Prove2me | Theorems.hex_48.hex_20.Thm_MultidimBFM_section_7_result
-- name    : MultidimBFM.section_7_result
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:32:17.752732+00:00
-- url     : https://prove2.me/theorems/482031c1-80b3-5037-b818-203215c3e9fa
-- title:
--   Section 7 result (unnumbered) — subadditive valuations: universally BF with value ≥ OPT_Bench/(144γ + 1), an O(log k)-approximation (corrected: ∅ at V₁ = 0; 2ndOpt never pays for ∅)
-- statement:
--   For a monotone subadditive valuation $v\ge0$, monotone normalized cost classes (no no-overbidding) and $B>0$:
--   (i) if $v_{prxos}\ge0$ is player-respecting XOS with $v(S)/\gamma\le v_{prxos}(S)\le v(S)$ ($\gamma\ge1$), Algorithm XOS-Gen with step 3 computed for $v_{prxos}$ (cap $\lambda V_1/\gamma$, price $\lambda V_1/(\gamma B)$), $\lambda=0.5$, $p=128\gamma/(144\gamma+1)$ and any selection rules, together with suitable payments, is universally budget feasible with expected value at least $\mathrm{OPT}_{Bench}(v,B,c)/(144\gamma+1)$;
--   (ii) with $v_{prxos}=g_{prxos}$ and $\gamma$ the maximal integrality gap of Lemma 7.2, this is an $O(\log k)$-approximation: there is $C>0$ with expected value at least $\mathrm{OPT}_{Bench}(v,B,c)/(C(1+\log k))$ for every instance.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: randomized mechanism (random player split, coin) together with suitable payments → FinMixMech over the finite outcome space with the algorithm’s probabilities and an existentially quantified payment rule for every outcome, a function of the reported profile; reason: the algorithm draws finitely many random bits; universal budget feasibility = every outcome of positive probability is a deterministic budget-feasible mechanism
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: step 3 with price κ = λV₁/B for every V₁ ≥ 0 → step 3 outputs ∅ (no payment) when V₁ = 0; reason: at V₁ = 0 (e.g. N₁ = ∅, probability 2^{-k}) κ = 0: the printed VCG payment (1/κ)(…) is undefined and step 3 ignores costs (an item with v(e) = 0 and c(e) > B may be selected, and no payment is then both IR and within budget); the value analysis only uses v(S*) ≥ λV₁/2 − opt^(2), which ∅ meets at V₁ = 0 (DISPROOF.md)
--   - correction: Mechanism 2ndOpt pays B to î also when Ŝ = ∅ → Ŝ = ∅ is chosen whenever ∅ ∈ ⋃_i S_i, and then nothing is paid; reason: for v ≡ 0, ∅ ∈ S_k is a minimum-cost set and the printed payment B violates no positive transfers; the repaired rule is truthful, IR, NPT and coincides with the printed one when ∅ ∉ ⋃_i S_i (DISPROOF.md)
--   - encoding: O(log k)-approximation → ∃ C > 0 before every instance with OPT_Bench ≤ C (1 + log k) E[v(f(c))]; reason: O(·) with an absolute constant; 1 + log k avoids log 1 = 0
--   - reading: "we proceed as in Algorithm XOS-Gen with the only change … in step 3" → V₁ = V*₁ and Mechanism 2ndOpt are computed with v; only step 3 uses v_prxos; reason: p. 34: "the only change being that in step 3 … we now compute S* ← argmax{v_prxos(S) − …}"
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §7, pp. 33–34, PDF 34–35

import Mathlib
import Definitions.hex_d1.hex_6a.Def_MultidimBFM_PlayerRespecting

namespace MultidimBFM

/-- **Section 7 result** (unnumbered; Neogi, Pashkovich and Swamy, Multidimensional
Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §7, pp. 33–34, PDF 34–35). For monotone
subadditive valuations, without no-overbidding: (i) if `v_prxos` is player-respecting XOS with
`v/γ ≤ v_prxos ≤ v`, then Algorithm XOS-Gen with step 3 run on `v_prxos` (cap `λV₁/γ`, price
`λV₁/(γB)`), `λ = 0.5` and `p = 128γ/(144γ + 1)`, with suitable payments, is universally budget
feasible with expected value at least `OPT_Bench(v, B, c)/(144γ + 1)`; (ii) hence (with
`v_prxos = g_prxos` and `γ` the integrality gap of Lemma 7.2) an `O(log k)`-approximation
universally budget-feasible mechanism for general costs.

**Formalization Note.** Monotone subadditive valuation `v ≥ 0`, monotone normalized cost classes,
`B > 0`, all selection rules; step 3 outputs `∅` when `V₁ = 0` (boundary repair). Part (ii) has a
constant `Cst` chosen before every instance and `1 + log k` in place of `log k`. -/
theorem section_7_result :
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → IsMonotone v →
      IsSubadditive v → ∀ (γ : ℝ), 1 ≤ γ → ∀ (vprx : Finset (Fin n) → ℝ),
      (∀ S, 0 ≤ vprx S) → IsPRXOS owner vprx → (∀ S, v S / γ ≤ vprx S ∧ vprx S ≤ v S) →
      ∀ (B : ℝ), 0 < B →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsSec7Sel owner C v B (1 / 2) γ vprx sel →
      ∀ (sel2 : Profile n k → Fin k × Finset (Fin n)), IsSecondOptSel owner C v B sel2 →
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (128 * γ / (144 * γ + 1))) (xosGenAlloc owner v B sel sel2)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / (144 * γ + 1) ≤
            (FinMixMech.ofRules (coinProb (128 * γ / (144 * γ + 1)))
              (xosGenAlloc owner v B sel sel2) pay).expValue v c) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ),
      IsValuation v → IsMonotone v → IsSubadditive v → ∀ (B : ℝ), 0 < B →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)),
        IsSec7Sel owner C v B (1 / 2) (pfcGamma owner v) (gPrxos owner v) sel →
      ∀ (sel2 : Profile n k → Fin k × Finset (Fin n)), IsSecondOptSel owner C v B sel2 →
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (128 * pfcGamma owner v / (144 * pfcGamma owner v + 1)))
            (xosGenAlloc owner v B sel sel2) pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c ≤ Cst * (1 + Real.log k) *
            (FinMixMech.ofRules (coinProb (128 * pfcGamma owner v / (144 * pfcGamma owner v + 1)))
              (xosGenAlloc owner v B sel sel2) pay).expValue v c) := by sorry

end MultidimBFM
