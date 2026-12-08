-- Prove2me | Theorems.hex_1b.hex_96.Thm_RenyiNonaddAllP_lemma_A_2
-- name    : RenyiNonaddAllP.lemma_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:19.318705+00:00
-- url     : https://prove2.me/theorems/1b96523d-292a-5bef-8f8c-52a6eee22de0
-- title:
--   Lemma A.2 (second logarithmic variation): $\frac{d^2}{d\varepsilon^2}F(I_k+\varepsilon H)|_0=c_0(\operatorname{Tr}H)^2+c_1\operatorname{Tr}H^2$
-- statement:
--   In the setting of Appendix A-C ($k\ge2$, $t\in(k^{-2},1)$), for every Hermitian $H\in M_k$ the function $\varepsilon\mapsto F(I_k+\varepsilon H)$, $F(X)=\int\log x\,d\mu_X(x)$ (94), has second derivative
--   $$\frac{d^2}{d\varepsilon^2}F(I_k+\varepsilon H)\Big|_0=c_0(\operatorname{Tr}H)^2+c_1\operatorname{Tr}(H^2),\qquad c_1=-\frac{k(1-t)}{D_{k,t}},\quad c_0=\frac{-1-kc_1}{k^2},\qquad(95)$$
--   with $D_{k,t}=k^4t-2k^2t+1$.
--
--   Differences from the source:
--   - reading: free additive convolution ⊞ (law of a sum of free variables) → freeConv via the R-transform (R_{µ⊞ν} = R_µ + R_ν near 0); reason: equivalent characterization for compactly supported measures, (74)
--   - encoding: "has second derivative … at 0" → the function is differentiable on a neighbourhood of 0 and its derivative has the stated derivative at 0; reason: this is the existence and value of the second derivative
--   - encoding: standing assumptions of Appendix A-C: k fixed (k ≥ 2), t > k^{-2} (positive lower spectral bound, p. 17) → 2 ≤ k, 1/k² < t < 1 as hypotheses; reason: copied from the subsection preamble; they make F finite near I_k
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Lemma A.2, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Lemma A.2** (Second logarithmic variation; arXiv:2607.15210v2, p. 17). In the setting of
Appendix A-C (`k ≥ 2`, `t ∈ (k⁻², 1)`), for every Hermitian `H` the function `ε ↦ F(I_k + εH)`,
`F(X) = ∫ log x dµ_X(x)`, is differentiable near `0` and its derivative has derivative
`c₀ (Tr H)² + c₁ Tr(H²)` at `0` (95), `c₁ = −k(1−t)/(k⁴t − 2k²t + 1)`, `c₀ = (−1 − kc₁)/k²`. -/
theorem lemma_A_2 (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht1 : 1 / (k : ℝ) ^ 2 < t) (ht2 : t < 1)
    (H : Matrix (Fin k) (Fin k) ℂ) (hH : H.IsHermitian) :
    (∀ᶠ ε in 𝓝 (0 : ℝ),
        DifferentiableAt ℝ (fun ε : ℝ => Flog k t (1 + ((ε : ℝ) : ℂ) • H)) ε) ∧
      HasDerivAt (deriv (fun ε : ℝ => Flog k t (1 + ((ε : ℝ) : ℂ) • H)))
        (c0 k t * (H.trace.re) ^ 2 + c1 k t * (H * H).trace.re) 0 := by sorry

end RenyiNonaddAllP
