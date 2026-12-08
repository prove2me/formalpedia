-- Prove2me | Theorems.hex_31.hex_90.Thm_WangWildeExactCost_proposition_14
-- name    : WangWildeExactCost.proposition_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:10.954602+00:00
-- url     : https://prove2.me/theorems/319069f3-2fc3-535e-9837-708d4496d3d1
-- title:
--   Proposition 14 (No convexity) — $E_\kappa(N)>\frac12(E_\kappa(N_1)+E_\kappa(N_2))$ for $N=\frac12(N_1+N_2)$ (corrected: $E_\kappa(N_2)$ for the second $E_\kappa(N_1)$ in (114))
-- statement:
--   The κ-entanglement of quantum channels is not convex in general. For the qubit channels $N_1(\rho)=\rho$ and $N_2(\rho)=|0\rangle\langle0|\rho|0\rangle\langle0|+|1\rangle\langle1|\rho|1\rangle\langle1|$ of the proof and their average $N=\frac12(N_1+N_2)$,
--   $$E_\kappa(N)>\tfrac12\bigl(E_\kappa(N_1)+E_\kappa(N_2)\bigr),$$
--   and consequently it is not the case that $E_\kappa(\frac12(N_1'+N_2'))\le\frac12(E_\kappa(N_1')+E_\kappa(N_2'))$ for all qubit channels $N_1',N_2'$.
--
--   Differences from the source:
--   - correction: (114): E_κ(N) > ½(E_κ(N₁) + E_κ(N₁)) → E_κ(N) > ½(E_κ(N₁) + E_κ(N₂)); reason: typo: as printed the right side is ½(1 + 1) = 1 > log₂(3/2) = E_κ(N), so (114) is false; the text just before computes E_κ(N₁) = 1 and E_κ(N₂) = 0, and the proposition (non-convexity) needs the N₂ term
--   - encoding: E_κ(N) > ½(E_κ(N₁) + E_κ(N₂)) → E_κ(N₁) + E_κ(N₂) < 2 · E_κ(N) in EReal; reason: EReal has no convenient halving; equivalent for these finite values
--   - generalization: not generally convex → the concrete strict inequality for the proof's N₁, N₂ together with the failure of convexity; reason: the concrete inequality is the proof's claim; the second conjunct is the proposition itself
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 14 (No convexity), p. 11

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 14 (No convexity)** (arXiv:1809.09592v2, p. 11; proof, Eqs. (112)-(114), with the
printed `E_κ(N₁) + E_κ(N₁)` in (114) corrected to `E_κ(N₁) + E_κ(N₂)`). For the qubit identity
`N₁`, the completely dephasing channel `N₂` and `N = (N₁ + N₂)/2`,
`E_κ(N) > (E_κ(N₁) + E_κ(N₂))/2`; hence the κ-entanglement of channels is not convex. -/
theorem proposition_14 :
    kappaChannel idQubit + kappaChannel fullDephasing < 2 * kappaChannel halfMix ∧
    ¬ (∀ N₁ N₂ : Op (Fin 2) → Op (Fin 2), IsTraceClassChannel N₁ → IsTraceClassChannel N₂ →
        2 * kappaChannel (fun X => (1 / 2 : ℂ) • (N₁ X + N₂ X)) ≤
          kappaChannel N₁ + kappaChannel N₂) := by sorry

end WangWildeExactCost
