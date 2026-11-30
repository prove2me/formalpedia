-- Prove2me | Theorems.hex_0a.hex_e5.Thm_EthierKurtz_cadlag_subsequence_coupling
-- name    : EthierKurtz.cadlag_subsequence_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:56:58.995813+00:00
-- url     : https://prove2.me/theorems/0ae5c385-4190-4893-a565-1ecece7366ca
-- title:
--   Subsequence Skorohod coupling for C-tight càdlàg processes
-- statement:
--   For each $n$ let $X_n$ be an $\mathbb R^d$-valued process with measurable coordinates $X_n(t)$ and càdlàg paths on a probability space $(\Omega_n,P_n)$. Assume:
--
--   1. (**compact containment**) for every $T\ge0$ and $\eta>0$ there is $R$ with $P_n(\exists\,t\le T:\ |X_n(t)|>R)\le\eta$ for all large $n$;
--   2. (**modulus condition**) for all $T\ge0$ and $\varepsilon,\eta>0$ there is $\delta>0$ with
--   $$P_n\bigl(\exists\, s,t\le T,\ |s-t|\le\delta,\ |X_n(s)-X_n(t)|\ge\varepsilon\bigr)\le\eta$$
--   for all large $n$.
--
--   Then there are a subsequence $(\psi(n))$ and a probability space carrying a continuous process $Z$ and càdlàg processes $Z_n$ such that:
--
--   - each $Z_n$ has the same complete path law as $X_{\psi(n)}$;
--   - almost surely, $Z_n\to Z$ uniformly on every compact time interval.
--
--   This is the continuous-limit form of Prohorov's theorem in $D_{\mathbb R^d}[0,\infty)$, combined with the Skorohod representation (Ethier–Kurtz, Chapter 3, Theorems 1.8, 7.2 and 10.2). The two conditions characterize C-tightness, so limit points have continuous paths.
--
--   **Formalization Note** The common space is a product of the continuous-path subtype with a sequence of càdlàg-path subtypes. Path laws are image measures on the product $\sigma$-algebra of $(\mathbb R^d)^{[0,\infty)}$.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 3, Theorem 1.8 (Skorohod representation), Theorem 7.2 and Theorem 10.2 (continuous limits)

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- (B) subsequence coupling for càdlàg processes with compact containment and modulus. -/
theorem cadlag_subsequence_coupling {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hXmeas : ∀ n t, Measurable (X n t)) (hXpath : ∀ n, HasCadlagPaths (X n))
    (hB : ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η →
      ∃ R : ℝ, ∀ᶠ n in atTop, P n {w | ∃ t : ℝ≥0, t ≤ T ∧ R < ‖X n t w‖} ≤ ENNReal.ofReal η)
    (hmod : ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖X n s w - X n t w‖} ≤ ENNReal.ofReal η) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)})),
      IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => X (ψ n) t w) (P (ψ n))) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) := by sorry
