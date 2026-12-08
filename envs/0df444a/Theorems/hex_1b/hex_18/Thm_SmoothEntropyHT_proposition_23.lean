-- Prove2me | Theorems.hex_1b.hex_18.Thm_SmoothEntropyHT_proposition_23
-- name    : SmoothEntropyHT.proposition_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:30.930129+00:00
-- url     : https://prove2.me/theorems/1b18d63a-7a61-582a-bedb-fc69d466b990
-- title:
--   Proposition 23 — $C^{(1)}_\varepsilon(W)\ge D^{\sqrt{1-(\varepsilon')^2}}_{\max}(\rho_{XB}(p)\|\rho_X(p)\otimes\rho_B(p))+\log\frac{\varepsilon'(\varepsilon-\varepsilon')^2}{8\varepsilon}$
-- statement:
--   Let $W:X\to D(H_B)$ be a channel and $0<\varepsilon'<\varepsilon<1$. For every $p\in P_f(X)$,
--   $$C^{(1)}_\varepsilon(W)\ge D^{\sqrt{1-(\varepsilon')^2}}_{\max}(\rho_{XB}(p)\|\rho_X(p)\otimes\rho_B(p))+\log\frac{\varepsilon'(\varepsilon-\varepsilon')^2}{8\varepsilon}\qquad(33).$$
--
--   Differences from the source:
--   - reading: 'in the setting of Theorem 19' (0 < eps' < eps < eps'' < 1) → 0 < eps' < eps < 1; reason: eps'' does not occur in (33), and the proof (p. 12) starts from 'Let 0 < eps' < eps < 1'
--   - encoding: the classical register H_X with orthonormal basis {|x>}, x in X → the span of |x> for x in the support of p; reason: the vectors with p(x) = 0 do not enter rho_XB(p), and the divergences do not depend on the embedding
--   - encoding: codes with M in N → codes with 1 ≤ M; reason: M = 0 messages is not a code (p_e would divide by 0)
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: C^(1)_eps and D^eps_max with values in [-inf, +inf] (log 0 = -inf, +inf off support) → C^(1)_eps and D^eps_max valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Proposition 23, p. 11

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Proposition 23, Eq. (33), p. 11: for a channel `W : X → D(H_B)`, `0 < ε' < ε < 1` and every
`p ∈ P_f(X)`,
`C^{(1)}_ε(W) ≥ D^{√(1−(ε')²)}_max(ρ_{XB}(p) ‖ ρ_X(p) ⊗ ρ_B(p)) + log (ε'(ε − ε')²/(8ε))`. -/
theorem proposition_23 {X b : Type} [Fintype b] [DecidableEq b]
    (W : X → Matrix b b ℂ) (hW : IsChannel W)
    (ε' ε : ℝ) (h0 : 0 < ε') (h1 : ε' < ε) (h2 : ε < 1) (p : FinDist X) :
    chiMaxProd (Real.sqrt (1 - ε' ^ 2)) W p +
        ((Real.logb 2 (ε' * (ε - ε') ^ 2 / (8 * ε)) : ℝ) : EReal) ≤ oneShotCap ε W := by sorry

end SmoothEntropyHT
