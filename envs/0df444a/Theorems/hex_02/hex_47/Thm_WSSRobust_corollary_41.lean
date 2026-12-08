-- Prove2me | Theorems.hex_02.hex_47.Thm_WSSRobust_corollary_41
-- name    : WSSRobust.corollary_41
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:52:06.118981+00:00
-- url     : https://prove2.me/theorems/0247348d-3452-580e-83e0-9bc83a6060bc
-- title:
--   Corollary 41 (single-shot guarantee): $\Pr[\tfrac12\|\hat p-p\|_1>\delta]\le E^\star/\delta$ and $\Pr[\tfrac12\|\hat p-p\|_1\le3E^\star]\ge2/3$
-- statement:
--   Let $n\ge1$, $\rho$ a state and $p=\operatorname{spec}\rho$. For every input state $\omega$, every real $E^\star\ge\mathbb E^\omega_{\rm meas}[\tfrac12\|\hat p-p\|_1]$ and every precision $\delta>0$:
--
--   - $\Pr^\omega_{\rm meas}[\tfrac12\|\hat p-p\|_1>\delta]\le E^\star/\delta$;
--   - $\Pr^\omega_{\rm meas}[\tfrac12\|\hat p-p\|_1\le3E^\star]\ge2/3$.
--
--   In particular, both hold with $E^\star=\varepsilon+\eta(n,d)$ for every admissible input $E(\rho^{\otimes n})$, $E\in\mathcal C^\otimes_\varepsilon$, and with $E^\star=\frac1n\|\omega-\rho^{\otimes n}\|_{W_1}+\eta(n,d)$ for every input $\omega$.
--
--   Differences from the source:
--   - generalization: for every admissible input and every worst-case expected error E⋆ → for every input state ω and every real E⋆ ≥ E^ω_meas[L], together with the two instances E⋆ = ε + η(n,d) (admissible inputs) and E⋆ = ε_W(ω) + η(n,d) (every input); reason: Markov's inequality needs only E⋆ ≥ E^ω[L]; the instances are the source's admissible-input statement and its §B.1 general-input variant
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Corollary 41, p. 24

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Corollary 41 (Single-shot guarantee), arXiv:2610.03582v3, p. 24. For every input state `ω`,
every bound `E⋆ ≥ E^ω_meas[½‖p̂ − p‖₁]` and every precision `δ > 0`,
`Pr^ω_meas[½‖p̂ − p‖₁ > δ] ≤ E⋆/δ`, and a single run is within `3E⋆` with probability at least
`2/3`. In particular this holds with `E⋆ = ε + η(n, d)` for every admissible input
`E(ρ^{⊗n})`, `E ∈ C⊗_ε`, and with `E⋆ = (1/n)‖ω − ρ^{⊗n}‖_{W1} + η(n, d)` for every input `ω`. -/
theorem corollary_41 {d n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) :
    (∀ (ω : Op d n) (Estar : ℝ), IsDensityMatrix ω → expMeas ω (loss (spec ρ)) ≤ Estar →
      (∀ δ : ℝ, 0 < δ → probMeas ω (fun lam => δ < loss (spec ρ) lam) ≤ Estar / δ) ∧
      2 / 3 ≤ probMeas ω (fun lam => loss (spec ρ) lam ≤ 3 * Estar)) ∧
    (∀ ε : ℝ, 0 ≤ ε → ∀ ω ∈ productClass n ρ ε,
      (∀ δ : ℝ, 0 < δ →
        probMeas ω (fun lam => δ < loss (spec ρ) lam) ≤ (ε + eta n d) / δ) ∧
      2 / 3 ≤ probMeas ω (fun lam => loss (spec ρ) lam ≤ 3 * ε + 3 * eta n d)) ∧
    (∀ ω : Op d n, IsDensityMatrix ω →
      (∀ δ : ℝ, 0 < δ → probMeas ω (fun lam => δ < loss (spec ρ) lam) ≤
        (w1Dist ω (piKron n ρ) / n + eta n d) / δ) ∧
      2 / 3 ≤ probMeas ω (fun lam => loss (spec ρ) lam ≤
        3 * (w1Dist ω (piKron n ρ) / n + eta n d))) := by sorry

end WSSRobust
