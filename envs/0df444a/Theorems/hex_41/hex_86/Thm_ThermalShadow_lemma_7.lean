-- Prove2me | Theorems.hex_41.hex_86.Thm_ThermalShadow_lemma_7
-- name    : ThermalShadow.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:40.045044+00:00
-- url     : https://prove2.me/theorems/41869f71-41d5-507c-bfcd-fbae8702ea04
-- title:
--   Lemma 7 — low-probability hybrid bound $\tfrac12\|\rho_F-\rho_{f_0}\|_1\le T\max_b\sqrt{\mathbb E|e^{\pi if(b)}-e^{\pi if_0(b)}|^2}\le2T\max_b\sqrt{\Pr[f(b)\neq f_0(b)]}$
-- statement:
--   Let $B$ be a finite set and $W$ a finite workspace. Consider a quantum algorithm with unitaries $U_0,\dots,U_T$ and initial state $\rho_0$ that makes $T$ queries to the controlled phase oracle $cO_f\otimes I_W$, where $O_f|b\rangle=e^{\pi if(b)}|b\rangle$. Let $\mu$ be a distribution on the Boolean functions $B\to\{0,1\}$; the paper's finite set $F$ is its support. Let $\rho_F=\mathbb E_{f\sim\mu}\rho_f$, and let $\rho_{f_0}$ be the output with oracle $O_{f_0}$ for a fixed $f_0:B\to\mathbb R$. Then
--   $$\tfrac12\|\rho_F-\rho_{f_0}\|_1\le T\max_{b\in B}\sqrt{\mathbb E_\mu|e^{\pi if(b)}-e^{\pi if_0(b)}|^2}\le2T\max_{b\in B}\sqrt{\Pr_\mu[f(b)\neq f_0(b)]}.$$
--
--   Differences from the source:
--   - reading: Of0 with f0 of unspecified type → f₀ : B → ℝ; reason: the lemma defines O_f for every f : B → ℝ; the application uses f₀ with values in {0,1}
--   - generalization: a finite set F of functions with some distribution; the algorithm's initial state (WLOG |0⟩ in the proof) → any distribution μ on all Boolean functions B → {0,1} (F = its support) and any initial density matrix ρ₀; reason: every finite F with a distribution is the support of such a μ; a pure initial state is a special case
--   - encoding: max over b ∈ B → iSup over the finite type B; reason: the maximum of finitely many reals (0 for empty B, where both sides vanish)
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Lemma 7, p. 21

import Mathlib
import Definitions.hex_24.hex_61.Def_ThermalShadow_PhaseQuery

/-!
# Lemma 7 — the hybrid method in the low-probability regime

Chen, Gilyén, arXiv:2603.16845v2, Lemma 7, p. 21 (restated p. 24).

**Algorithm.** `B` is a finite label set and `W` any finite workspace. A quantum algorithm makes
`T` queries to the controlled phase oracle `cO_f ⊗ I_W`, where `O_f|b⟩ = e^{πi f(b)}|b⟩`. It is
given by unitaries `U_0, …, U_T` on `ℂ² ⊗ ℂ^B ⊗ ℂ^W` and an initial state `ρ₀`.

**Oracles.**
* `f` is drawn from a distribution `μ` on the Boolean functions `B → {0,1}`. The paper's finite set
  `F` is the support of `μ`. The averaged output is `ρ_F = E_{f∼μ} ρ_f`.
* `f₀ : B → ℝ` is any fixed function, with output `ρ_{f₀}`.

**Conclusion.**
`½‖ρ_F − ρ_{f₀}‖₁ ≤ T max_b √(E_μ |e^{πi f(b)} − e^{πi f₀(b)}|²) ≤ 2T max_b √(Pr_μ[f(b) ≠ f₀(b)])`.
-/

namespace ThermalShadow

open Matrix

/-- **Lemma 7** (arXiv:2603.16845v2, p. 21). -/
theorem lemma_7 {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] {T : ℕ}
    (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ)
    (ρ₀ : Matrix (Bool × B × W) (Bool × B × W) ℂ) (hρ₀ : IsDensity ρ₀)
    (μ : (B → Bool) → ℝ) (hμ0 : ∀ f, 0 ≤ μ f) (hμ1 : ∑ f, μ f = 1) (f₀ : B → ℝ) :
    traceNorm (mixedQueryOutput (fun j => (U j : Matrix _ _ ℂ)) ρ₀ μ -
        queryOutput (fun j => (U j : Matrix _ _ ℂ)) ρ₀ f₀) / 2 ≤
      T * ⨆ b, Real.sqrt (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2) ∧
    (T : ℝ) * ⨆ b, Real.sqrt (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2) ≤
      2 * T * ⨆ b, Real.sqrt (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f) := by sorry

end ThermalShadow
