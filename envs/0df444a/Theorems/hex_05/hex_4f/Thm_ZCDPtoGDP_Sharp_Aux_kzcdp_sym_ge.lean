-- Prove2me | Theorems.hex_05.hex_4f.Thm_ZCDPtoGDP_Sharp_Aux_kzcdp_sym_ge
-- name    : ZCDPtoGDP.Sharp.Aux.kzcdp_sym_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:08.958605+00:00
-- url     : https://prove2.me/theorems/054f77f4-49d2-5b5e-81ef-6e922bb92e06
-- title:
--   $K_{\mathrm{zCDP}}(\sigma(-d),\sigma(d))\ge d\tanh(d/2)$
-- statement:
--   Let $\sigma(t)=(1+e^{-t})^{-1}$ and, for $0\le p,q\le1$,
--   $$K_{\mathrm{zCDP}}(p,q)=\sup_{\eta>1}\frac1\eta\max\{D_\eta(\mathrm{Bern}(p)\|\mathrm{Bern}(q)),D_\eta(\mathrm{Bern}(q)\|\mathrm{Bern}(p))\}.$$
--   For every $d\ge0$,
--   $$K_{\mathrm{zCDP}}(\sigma(-d),\sigma(d))\ge d\tanh(d/2).$$
--
--   This is the symmetric case $c=0$ of the bound $K_{\mathrm{zCDP}}\ge K(c,d)$: letting $\eta\downarrow1$, the Rényi divergence tends to the Kullback–Leibler divergence $\mathrm{KL}(\mathrm{Bern}(\sigma(-d))\|\mathrm{Bern}(\sigma(d)))=d\tanh(d/2)$.
--
--   **Formalization Note** $K_{\mathrm{zCDP}}$ is the platform definition `kZCDP`, a supremum in `EReal`.
-- source:
--   Chen, Pandey, Awan, Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy, STOC 2027 submission #235, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/235.pdf, App. B.2, p. 15 (last paragraph) and proof of Lemma 20, p. 21 (letting η↓1 in (9))

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZCDPtoGDP.Sharp.Aux
open ZCDPtoGDP.Sharp

theorem kzcdp_sym_ge (d : ℝ) (hd : 0 ≤ d) :
    ((d * Real.tanh (d / 2) : ℝ) : EReal) ≤ kZCDP (Real.sigmoid (-d)) (Real.sigmoid d) := by sorry

end ZCDPtoGDP.Sharp.Aux
