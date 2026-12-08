-- Prove2me | Theorems.hex_33.hex_e9.Thm_WangWildeExactCost_dephasing_cost
-- name    : WangWildeExactCost.dephasing_cost
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:51.666681+00:00
-- url     : https://prove2.me/theorems/33e921c1-ed61-5b15-adda-d3a596bca146
-- title:
--   Eqs. (236)-(238) — $E_{\rm PPT}(\mathcal D_q)=E_{\rm PPT}(J^{\mathcal D_q}/2)=E_N(J^{\mathcal D_q}/2)=\log_2(1+2|q-1/2|)$
-- statement:
--   For the qubit dephasing channel $\mathcal D_q(\rho)=(1-q)\rho+qZ\rho Z$, $q\in[0,1]$,
--   $$E_{\rm PPT}(\mathcal D_q)=E_{\rm PPT}(J^{\mathcal D_q}/2)=E_N(J^{\mathcal D_q}/2)=\log_2(1+2|q-1/2|).$$
--
--   Differences from the source:
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eqs. (236)-(238), p. 22

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Eqs. (236)-(238)** (arXiv:1809.09592v2, p. 22). For the qubit dephasing channel `D_q`,
`q ∈ [0,1]`: `E_PPT(D_q) = E_PPT(J^{D_q}/2) = E_N(J^{D_q}/2) = log₂(1 + 2|q − 1/2|)`. -/
theorem dephasing_cost (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    seqCost (dephasing q) = stateCost ((1 / 2 : ℂ) • choi (dephasing q)) ∧
    stateCost ((1 / 2 : ℂ) • choi (dephasing q)) = logNeg ((1 / 2 : ℂ) • choi (dephasing q)) ∧
    logNeg ((1 / 2 : ℂ) • choi (dephasing q)) =
      ((Real.logb 2 (1 + 2 * |q - 1 / 2|) : ℝ) : EReal) := by sorry

end WangWildeExactCost
