-- Prove2me | Theorems.hex_20.hex_77.Thm_QMAQCMASpecForr_claim_12_13
-- name    : QMAQCMASpecForr.claim_12_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:55.967902+00:00
-- url     : https://prove2.me/theorems/2077e400-2f56-5ab1-822e-22b3aa14e497
-- title:
--   Claim 12.13 (corrected: Flat(−κΣk_iz_i/2) → Flat(κΣk_iz_i/2)) (proof of Lemma 12.11) (p. 68): AKraus approximates ∏ p_{x_i}(exp(−κW_i/2)) on condensates
-- statement:
--   Under the hypotheses of Claim 12.12 and for every $r\ge0$: $\big\|\big(\prod_{i=1}^Tp_{x_i}(\exp(-\kappa W_i/2))-\mathrm{AKraus}_{\varepsilon,\mathbf x}(W_1,\dots,W_T)\big)\mathrm{Con}_r\big\|_{op}\le\varepsilon/2$ (165), where $\mathrm{AKraus}_{\varepsilon,\mathbf x}$ is the polynomial (164) built from $\mathrm{Flat}_{\varepsilon/(2\cdot2^T),JM,r}$ (147) with $J=\sum_ik_i$, evaluated at the argument $\kappa\sum_ik_iz_i/2$.
--
--   Differences from the source:
--   - correction: (164): Flat_{eps/(2*2^T)}(-kappa sum_i k_i z_i/2) → Flat_{eps/(2*2^T)}(kappa sum_i k_i z_i/2); reason: typo: Flat approximates exp(-W) (Lemma 12.10), (166) uses Flat(sum_j kappa W_{i_j}/2) for prod_j exp(-kappa W_{i_j}/2), and (168b) compares with exp(-kappa sum_i k_i W_i/2)
--   - reading: Flat's parameters w = 36 M^2 ln(2/eps), d = 4((9M+1)ln(1/eps) + ln 2) + r, and the sum in (147) → w and d rounded up to integers; the sum over k = 0, …, d'; the M-parameter of Flat is J M with J = sum_i k_i (170a); reason: z^w needs an integer w; Taylor_d an integer degree; (147) uses all coefficients b_k of TCheby_{w,d'}
--   - reading: TSqrt summed to d'' → summed to ceil(d''); reason: as in Claim 12.12
--   - reading: Claim 12.13 inside the proof of Lemma 12.11 → the lemma's hypotheses and r >= 0 as binders; reason: the claim is stated in the proof
--   - encoding: coefficients a_k^{(s)} of z^s in the Chebyshev basis → explicit formula 2^{1-s} C(s, (s-k)/2) (k > 0), 2^{-s} C(s, s/2) (k = 0), for s - k even; reason: the unique Chebyshev expansion of z^s
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
-- source:
--   arXiv:2511.09551v2, Claim 12.13 (proof of Lemma 12.11), p. 68

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 12.13** (proof of Lemma 12.11; arXiv:2511.09551v2, p. 68). Under the hypotheses of
Claim 12.12 and for every `r ≥ 0`,
`‖(∏_{i=1}^T p_{x_i}(exp(−κW_i/2)) − AKraus_{ε,𝐱}(W₁, …, W_T)) · Con_r‖_op ≤ ε/2` (165), with
`AKraus_{ε,𝐱}` the polynomial (164) built from `Flat_{ε/(2·2^T)}` (147). -/
theorem claim_12_13 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (T : ℕ) (hT : 1 ≤ T) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (M : ℝ) (hM : 0 < M) (W : Fin T → Matrix (Fock n ℓ) (Fock n ℓ) ℂ)
    (hpsd : ∀ i, (W i).PosSemidef) (hcomm : ∀ i j, Commute (W i) (W j))
    (hW : ∀ i, Pred127 M (W i)) (x : Fin T → Bool) (r : ℕ) :
    opNorm ((oprod (fun i => polyOp (pPoly (dpp T ε) (x i)) (expHalf (W i))) -
      mvEvalOps (AKraus ε M r T x) W) * Con (r : ℝ)) ≤ ε / 2 := by sorry

end QMAQCMASpecForr
