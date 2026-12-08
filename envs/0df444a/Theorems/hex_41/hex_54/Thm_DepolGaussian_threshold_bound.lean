-- Prove2me | Theorems.hex_41.hex_54.Thm_DepolGaussian_threshold_bound
-- name    : DepolGaussian.threshold_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:24.714305+00:00
-- url     : https://prove2.me/theorems/41542e36-3ab4-5ddd-9329-487aeea60d83
-- title:
--   Threshold bound: $Q(\mathcal D_\eta)>0$ at $\eta=0.7294452$, hence $p_{\mathrm{th}}\ge0.2029161$
-- statement:
--   At transmissivity $\eta=0.7294452$, i.e. Pauli-error probability $p=\tfrac34(1-\eta)=0.2029161$, the qubit depolarizing channel has positive quantum capacity, $Q(\mathcal D_\eta)>0$ (there are $M$ and a state $\rho$ with $\frac1MI_c(\rho,\mathcal D_\eta^{\otimes M})>0$). Consequently the threshold satisfies $p_{\mathrm{th}}\ge0.2029161$.
--
--   Differences from the source:
--   - reading: quantum capacity Q (operational, cited to [2-4]), Q = lim = sup of (1/n) max_ρ I_c(ρ, N^{⊗n}) (I.11) → quantumCapacity = sup_{n≥1} (1/n) sup_ρ I_c(ρ, D_η^{⊗n}) in EReal; reason: the paper takes Q to be the regularized coherent information (I.11); the LSD theorem is not part of the paper
--   - reading: p_th = 'the supremum value of the noise parameter p for which the quantum capacity of D_p is positive' (p. 1) → sSup {p ∈ [0, 3/4] : Q(D_{1−4p/3}) > 0}; reason: [0, 3/4] is the parameter range of D_p (η = 1 − 4p/3 ∈ [0,1])
--   - encoding: η = 0.7294452, p = 0.2029161 → exact rationals 7294452/10^7 and 2029161/10^7; reason: 3(1 − 0.7294452)/4 = 0.2029161 exactly
-- source:
--   arXiv:2609.39747v3, Threshold bound p_th ≥ 0.2029161 (unlabelled main result, p. 5), p. 5

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Definitions.hex_3c.hex_fc.Def_DepolGaussian_Capacity

set_option autoImplicit false

namespace DepolGaussian

/-- Threshold bound (arXiv:2609.39747v3, p. 5; abstract and p. 1). At transmissivity
`η = 0.7294452` (Pauli-error probability `p = 3(1−η)/4 = 0.2029161`) the qubit depolarizing
channel has positive quantum capacity, `Q(D_η) > 0`; hence the threshold satisfies
`p_th ≥ 0.2029161`. -/
theorem threshold_bound :
    0 < quantumCapacity (depol (7294452 / 10 ^ 7)) ∧
      (2029161 / 10 ^ 7 : ℝ) ≤ depolThreshold := by sorry

end DepolGaussian
