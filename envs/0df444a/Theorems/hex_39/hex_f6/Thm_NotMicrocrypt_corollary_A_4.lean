-- Prove2me | Theorems.hex_39.hex_f6.Thm_NotMicrocrypt_corollary_A_4
-- name    : NotMicrocrypt.corollary_A_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:39.285951+00:00
-- url     : https://prove2.me/theorems/39f62a5a-a533-5847-b4bb-06dfef9ba7f1
-- title:
--   Corollary A.4 (Parameters for posterior learning)
-- statement:
--   For $0<\varepsilon,\delta<1/4$, put
--   - $A_0=L\ln2+\ln(8/\delta)$ (65),
--   - $s_2=\lceil8A_0/\varepsilon\rceil$ (66),
--   - $\gamma=\delta^2/(64s_2)$ (67),
--   - $s_1=\lceil2A_0/\gamma\rceil$ (68),
--   - $\zeta=\delta/(8s_2)$ (69).
--
--   If $\tau_1,\tau_2\le\delta/8$, then the learning algorithm of Proposition A.3 satisfies $\Pr[|\langle\psi_{K'}|\psi_K\rangle|^2<1-\varepsilon]\le\delta$ (70). It uses $s_1+s_2=O((L+\log(1/\delta))^2/(\varepsilon\delta^2))$ challenge copies.
--
--   Differences from the source:
--   - reading: s1 + s2 = O((L + log(1/δ))²/(εδ²)) → ∃ an absolute constant C (uniform in all parameters) bounding the quantity by C times the expression; reason: standard meaning of O(·); the proof gives explicit constants
--   - reading: L (the key length) with M = |K| → any L with |K| ≤ 2^L; reason: keys are L-bit strings (Section 5 notation, p. 16)
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Corollary A.4, p. 56

import Mathlib
import Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Corollary A.4 (Parameters for posterior learning)**, arXiv:2609.30253v1, p. 56. For
`0 < ε, δ < 1/4` and a key set of size at most `2^L`, put `A0 := L ln 2 + ln(8/δ)` (65),
`s2 := ⌈8A0/ε⌉` (66), `γ := δ²/(64 s2)` (67), `s1 := ⌈2A0/γ⌉` (68), `ζ := δ/(8 s2)` (69). If
`τ1, τ2 ≤ δ/8`, then the learning algorithm of Proposition A.3 (same objects as there) satisfies
`Pr[|⟨ψ_{K′}|ψ_K⟩|² < 1 − ε] ≤ δ` (70). It uses `s1 + s2 = O((L + log(1/δ))²/(εδ²))` challenge
copies: `s1 + s2 ≤ C (L + log₂(1/δ))²/(εδ²)` for an absolute constant `C`. -/
theorem corollary_A_4 :
    (∀ {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X]
      (π : κ → ℝ) (ψ : κ → X → ℂ) (L : ℕ) (ε δ : ℝ)
      (Post1 : (Fin (paramS1 L ε δ) → X) → κ → ℝ)
      (Post2 : (Fin (paramS2 L ε δ) → Bool × Bool × X × X) → κ → ℝ) (τ1 τ2 : ℝ)
      (ρ : κ → Matrix X X ℂ),
      IsDist π → (∀ k, IsUnitVec (ψ k)) → Fintype.card κ ≤ 2 ^ L →
      0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 / 4 →
      IsKernel Post1 → IsKernel Post2 →
      PostErrLE (jointBasis π ψ (paramS1 L ε δ)) Post1 τ1 →
      PostErrLE (jointSelf π ψ (paramS2 L ε δ)) Post2 τ2 →
      τ1 ≤ δ / 8 → τ2 ≤ δ / 8 →
      (∀ a, IsDensity (ρ a) ∧ traceDist (ρ a) (proj (posAmp (ψ a))) ≤ paramZeta L ε δ) →
      ∑ k, ∑ k', postLearnJoint π ψ (paramS1 L ε δ) (paramS2 L ε δ) Post1 ρ Post2 (k, k') *
          (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0) ≤ δ) ∧
    ∃ C : ℝ, ∀ (L : ℕ) (ε δ : ℝ), 0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 / 4 →
      ((paramS1 L ε δ + paramS2 L ε δ : ℕ) : ℝ) ≤
        C * ((L : ℝ) + Real.logb 2 (1 / δ)) ^ 2 / (ε * δ ^ 2) := by sorry

end NotMicrocrypt
