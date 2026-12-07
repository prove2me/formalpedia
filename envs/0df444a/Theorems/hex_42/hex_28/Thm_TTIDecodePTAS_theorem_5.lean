-- Prove2me | Theorems.hex_42.hex_28.Thm_TTIDecodePTAS_theorem_5
-- name    : TTIDecodePTAS.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:41.808392+00:00
-- url     : https://prove2.me/theorems/42286441-a2bf-57dc-9d1d-7c7ac0be21a4
-- title:
--   Theorem 5 (Structure Theorem) — patching and rerouting give an $r$-light $(1+\varepsilon)$-approximation for half the shifts (corrected: Properties 7, 8 clause 3)
-- statement:
--   Let $C$ be a code in plaquette normal form with $q$ qubits per vertex, let $g,\beta,g',\beta'$ be constants and $s_0\ge3$. There are constants $c_1,c_2>0$ (depending on $C$, $s_0$, $g,\beta,g',\beta'$) such that the following holds for every $\varepsilon>0$, every $L=s_0 2^{i_0}$, every line offsets $(c,d)$, every portal parameter $m'$ and lightness $r$ with
--   $$m=(3m'-2)q\ge\frac{c_1\log_2L}{\min(\varepsilon,1)},\qquad r\ge\frac{c_2}{\min(\varepsilon,1)},$$
--   and every syndrome $\sigma$ that has the Patching Property 7 (constants $g,\beta$) and the Rerouting Property 8 (constants $g',\beta'$), both with buffers of width two: for every error $e_0$ with syndrome $\sigma$, for at least half of the shifts $(a,b)\in[0,2^{i_0})^2$ there is an $r$-light error $e$ with syndrome $\sigma$ and
--   $$|e|\le(1+\varepsilon)|e_0|.$$
--
--   Together with Theorem 4 this says that the optimal $r$-light error is a $(1+\varepsilon)$-approximation for a random shift.
--
--   Differences from the source:
--   - reading: "at most m = c₁(log L)/ε portals on each line segment, r = c₂/ε" → m ≥ c₁ log₂ L/min(ε,1) and r ≥ c₂/min(ε,1); reason: m = (3m′−2)q is an integer, more portals and a larger r only lower the rerouting cost and enlarge the r-light set; min(ε,1) keeps every ε > 0 in the domain
--   - reading: constants c₁, c₂ → chosen after C, s₀, g, β, g′, β′ and before ε, L, (c,d), σ, e₀; reason: the proof chooses them from s₀, g, g′, β, β′ and A (Eqs. (10), (13)–(14))
--   - reading: s₀ a power of two → any s₀ ≥ 3; reason: the proof uses Lemma 6, whose hypothesis is s₀ ≥ 3
--   - correction: Properties 7 and 8 as printed → with clause 3 of each corrected (Properties module; DISPROOF.md §1–2); reason: the printed clauses fail for the toric code; the proof uses Property 7 only through B_T and Lemma 6 and Property 8 clause 3 only as the weight increase (Eq. (11))
--   - generalization: C a 2D TTI code → any code data in plaquette normal form; reason: the proof uses only Properties 7, 8 and Lemmas 6, 9
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Theorem 5, p. 10 (PDF 10), proof pp. 13–14

import Mathlib
import Definitions.hex_3a.hex_5a.Def_TTIDecodePTAS_Properties

namespace TTIDecodePTAS

open Finset

open Classical in
/-- **Theorem 5** (Structure Theorem, p. 10). For every code `C`, constants `g, β, g′, β′` and
`s₀ ≥ 3` there are constants `c₁, c₂ > 0` such that for every `ε > 0`, every `L = s₀ 2^{i₀}`, every
`(c, d)`, every `m'` and `r` with `m = (3m' − 2)q ≥ c₁ log₂ L / min(ε,1)` and
`r ≥ c₂ / min(ε,1)`, and every syndrome `σ` satisfying the Patching Property 7 (constants `g, β`) and
the Rerouting Property 8 (constants `g′, β′`), every error `e₀` with syndrome `σ` has the following
property for at least half of the shifts `(a, b) ∈ [0, 2^{i₀})²`: there is an `r`-light error `e`
with syndrome `σ` and `|e| ≤ (1 + ε)|e₀|`. -/
theorem theorem_5 (C : TTICode) (g β g' β' : ℝ) (s0 : ℕ) (hs0 : 3 ≤ s0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ε : ℝ, 0 < ε → ∀ (i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 →
        ∀ c d : ℕ, c < s0 → d < s0 → ∀ m' r : ℕ, ∀ σ : Gen C L → ZMod 2,
          Patching C s0 i0 c d 2 σ g β → Rerouting C s0 i0 c d 2 m' σ g' β' →
          c₁ * Real.logb 2 L / min ε 1 ≤ (portalBound C.q m' : ℝ) → c₂ / min ε 1 ≤ (r : ℝ) →
          ∀ e₀ : Err L C.q, syndrome C e₀ = σ →
            (2 ^ i0) ^ 2 ≤ 2 * ((range (2 ^ i0) ×ˢ range (2 ^ i0)).filter (fun ab : ℕ × ℕ =>
              ∃ e : Err L C.q, IsRLight s0 i0 ⟨ab.1, ab.2, c, d⟩ m' r e ∧ syndrome C e = σ ∧
                (weight e : ℝ) ≤ (1 + ε) * weight e₀)).card := by sorry

end TTIDecodePTAS
