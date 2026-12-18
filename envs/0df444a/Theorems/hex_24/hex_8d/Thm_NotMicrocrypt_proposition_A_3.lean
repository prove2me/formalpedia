-- Prove2me | Theorems.hex_24.hex_8d.Thm_NotMicrocrypt_proposition_A_3
-- name    : NotMicrocrypt.proposition_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:25.278672+00:00
-- url     : https://prove2.me/theorems/248d0f8a-d1a0-5db4-9662-228b03c8edb8
-- title:
--   Proposition A.3 — posterior learner: $\Pr[|\langle\psi_{K'}|\psi_K\rangle|^2<1-\varepsilon]\le\beta_2+E$, $\mathrm{TV}(L(K'),\pi)\le E$
-- statement:
--   Consider the posterior learning algorithm (pp. 53-54) with positive integers $s_1,s_2$, parameters $0<\varepsilon,\gamma,\zeta<1$, posterior samplers with errors $\tau_1,\tau_2$ for the ideal experiments, and reference states within trace distance $\zeta$ of $|\psi^+_a\rangle$. Let
--   - $\beta_1=\frac M2e^{-s_1\gamma/2}$ (60),
--   - $\beta_2=\frac M2e^{-s_2\varepsilon/8}$ (61),
--   - $E=\tau_1+\tau_2+\beta_1+\sqrt{s_2\gamma}+s_2\zeta$ (62),
--
--   where $M=|K|$. Then
--   $$\Pr[|\langle\psi_{K'}|\psi_K\rangle|^2<1-\varepsilon]\le\beta_2+E\qquad(63)$$
--   and $\mathrm{TV}(L(K'),\pi)\le E$ (64).
--
--   Differences from the source:
--   - reading: Step 2: "Using the procedure of Lemma 5.4, prepare s2 independent reference states, each at trace distance at most ζ from |ψ+_A⟩" → any reference preparation a ↦ ρ_a (density matrices) with T(ρ_a, |ψ+_a⟩⟨ψ+_a|) ≤ ζ, run independently for each reference; reason: the proof uses only the trace-distance bound (p. 55)
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Proposition A.3, p. 54

import Mathlib
import Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Proposition A.3**, arXiv:2609.30253v1, p. 54. For the posterior learning algorithm (pp. 53-54) on
a family of normalized states `|ψ_k⟩` on a finite set `X`, with `K ∼ π`, `M = |K|`, positive
integers `s1, s2`, parameters `0 < ε, γ, ζ < 1`, posterior samplers `Post1`, `Post2` with
posterior-sampling errors `τ1`, `τ2` for the ideal experiments `(K, X)`, `X | K = k ∼ p_k^{⊗s1}` and
`(K, Z)`, `Z | K = k ∼ S_k^{⊗s2}`, and any reference preparation `a ↦ ρ_a` with
`T(ρ_a, |ψ⁺_a⟩⟨ψ⁺_a|) ≤ ζ`: let `β1 := (M/2)e^{−s1γ/2}` (60), `β2 := (M/2)e^{−s2ε/8}` (61),
`E := τ1 + τ2 + β1 + √(s2γ) + s2ζ` (62). Then `Pr[|⟨ψ_{K′}|ψ_K⟩|² < 1 − ε] ≤ β2 + E` (63) and
`TV(L(K′), π) ≤ E` (64). -/
theorem proposition_A_3 {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X]
    (π : κ → ℝ) (hπ : IsDist π) (ψ : κ → X → ℂ) (hψ : ∀ k, IsUnitVec (ψ k))
    (s1 s2 : ℕ) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (ε γ ζ : ℝ)
    (hε : 0 < ε ∧ ε < 1) (hγ : 0 < γ ∧ γ < 1) (hζ : 0 < ζ ∧ ζ < 1)
    (Post1 : (Fin s1 → X) → κ → ℝ) (Post2 : (Fin s2 → Bool × Bool × X × X) → κ → ℝ)
    (hP1 : IsKernel Post1) (hP2 : IsKernel Post2) (τ1 τ2 : ℝ)
    (hτ1 : PostErrLE (jointBasis π ψ s1) Post1 τ1) (hτ2 : PostErrLE (jointSelf π ψ s2) Post2 τ2)
    (ρ : κ → Matrix X X ℂ) (hρ : ∀ a, IsDensity (ρ a) ∧ traceDist (ρ a) (proj (posAmp (ψ a))) ≤ ζ) :
    (∑ k, ∑ k', postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k') *
        (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0)
      ≤ (Fintype.card κ / 2 : ℝ) * Real.exp (-(s2 * ε / 8)) +
        (τ1 + τ2 + (Fintype.card κ / 2 : ℝ) * Real.exp (-(s1 * γ / 2)) +
          Real.sqrt (s2 * γ) + s2 * ζ)) ∧
    tv (fun k' => ∑ k, postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k')) π ≤
      τ1 + τ2 + (Fintype.card κ / 2 : ℝ) * Real.exp (-(s1 * γ / 2)) +
        Real.sqrt (s2 * γ) + s2 * ζ := by sorry

end NotMicrocrypt
