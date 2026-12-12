-- Prove2me | Theorems.hex_18.hex_25.Thm_AffineStorage_Ruin_tau_eq_of_first_claim_ruin
-- name    : AffineStorage.Ruin.tau_eq_of_first_claim_ruin
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-12T03:03:56.251101+00:00
-- url     : https://prove2.me/theorems/18254017-8dc3-58d3-84f6-7451a1fb4785
-- title:
--   Ruin occurs exactly at the first claim epoch when the claim overshoots the pre-jump surplus level: $\tau_x = T^-_0$ almost surely
-- statement:
--   For the surplus process $X$ started at $X_0=x>0$ with premium rate $p>0$ and interest rate
--   $r>0$, let $T^-_0$ and $T^+_0$ be the first claim and first up-jump epochs. On the event that the
--   first event is a claim ($T^-_0<T^+_0$) whose size $D$ overshoots the pre-jump surplus level
--   $L=\ell_x(T^-_0)=xe^{rT^-_0}+\frac pr(e^{rT^-_0}-1)$, the ruin time equals the claim epoch:
--
--   $$\tau_x = T^-_0\qquad\text{a.s. on } \{T^-_0<T^+_0,\ D\ge L\}.$$
--
--   Indeed, on $[0,T^-_0)$ neither stream fires, so $X_s=\ell_x(s)>0$ there (jump-free flow,
--   $a.s.$ path regularity), while $X_{T^-_0}=L-D\le 0$ and $X_{T^-_0-}=L$; hence the infimum defining
--   $\tau_x$ is attained at $T^-_0$. This is the ruin-branch fragment of the first-event analysis of
--   the ruin function and a building block of the first-step renewal identity
--   (`rho_first_step_identity`).
--
--   ## Formalization Note
--   The proof consumes a.s. facts of the type proved in `AffineStorage.Ruin.eq_2` (right-continuity,
--   left limits, jump identities; inlinable since the counting-function lemmas are short): positivity
--   of exponential inter-arrivals ($\mathrm{expMeasure}$ has no mass at $0$), the counting functions
--   at $T^-_0$ ($N_{\mathrm{up}}=0$, $N_{\mathrm{down}}=1$), and monotonicity of `ENNReal.ofReal`
--   to identify the infimum.
-- source:
--   Boxma & Mandjes (2021), Affine storage and insurance risk models, Math. Oper. Res. 46(4), §2.2 eq. (4), p. 1285 — child reduction of AffineStorage.Ruin.lemma_1

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology

namespace AffineStorage.Ruin

/-- Path-level fragment of the first-event analysis of the ruin time: if the first event is a
claim (`T⁻₀ < T⁺₀`) whose size overshoots the pre-jump surplus level
`ℓ_x(T⁻₀) = x e^{rT⁻₀} + (p/r)(e^{rT⁻₀} - 1)`, then ruin occurs exactly at the claim epoch,
`τ_x = T⁻₀`, almost surely. (No ruin can occur before `T⁻₀`: the jump-free flow keeps `X_s > 0`
on `(0, T⁻₀)` since `x, p, r > 0`.) -/
theorem tau_eq_of_first_claim_ruin (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) (x : ℝ) (hx : 0 < x) :
    ∀ᵐ ω ∂B.P,
      B.Tdown 0 ω < B.Tup 0 ω →
      x * Real.exp (P.r * B.Tdown 0 ω) + P.p / P.r * (Real.exp (P.r * B.Tdown 0 ω) - 1)
        ≤ B.Z (3, 0) ω →
      B.tau P x ω = ENNReal.ofReal (B.Tdown 0 ω) := by sorry

end AffineStorage.Ruin
