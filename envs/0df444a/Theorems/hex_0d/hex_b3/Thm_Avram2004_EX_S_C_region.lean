-- Prove2me | Theorems.hex_0d.hex_b3.Thm_Avram2004_EX_S_C_region
-- name    : Avram2004.EX.S_C_region
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:41.191787+00:00
-- url     : https://prove2.me/theorems/0db3acbf-4ceb-5900-a1f2-5123f6972718
-- title:
--   Theorem 1 on the region $u>0$, $0\le v<\Phi(u)$
-- statement:
--   Throughout, $X=(X_t)_{t\ge0}$ is a spectrally negative Lévy process on a probability space $(\Omega,\mathcal F,P)$ (a Lévy process with no positive jumps and non-monotone paths), Lévy with respect to a filtration $(\mathcal F_t)$, with Laplace exponent $\psi(\beta)=\log E[e^{\beta X_1}]$ and right inverse $\Phi(q)=\sup\{\beta\ge0:\psi(\beta)=q\}$. $W^{(q)}$ denotes the $q$-scale function ($W^{(q)}=0$ on $(-\infty,0)$ and $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx=1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$), and for the process started at $x$, $T_a^-=\inf\{t>0:x+X_t\le a\}$ and $T_b^+=\inf\{t>0:x+X_t\ge b\}$ (with $\inf\emptyset=\infty$). We write $Z^{(q)}_v$-type functions as $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$.
--
--   Under the standing assumptions, let $x\le s$, $k>0$, $u>0$, $0\le v<\Phi(u)$, $z=s-x$, let $\overline X_t=s\vee\sup_{0\le r\le t}(x+X_r)$, $Y_t=\overline X_t-(x+X_t)$ be the reflected process and $\tau_k=\inf\{t\ge0:Y_t\notin[0,k)\}$. Then $e^{-u\tau_k-vY_{\tau_k}}\mathbf 1_{\tau_k<\infty}$ is integrable and
--
--   $$E\bigl[e^{-u\tau_k-vY_{\tau_k}}\bigr]=e^{-vk}\Bigl(\mathcal Z(u,v,k-z)-W^{(u)}(k-z)\frac{v\mathcal Z(u,v,k)+(u-\psi(v))W^{(u)}(k)}{W^{(u)\prime}(k)}\Bigr).$$
--
--   **Formalization Note** This is one of the intermediate lemmas of a decomposition of Theorem 1 of the paper; `WW P X q` is $W^{(q)}$, `ZZ P X q v x` is $\mathcal Z(q,v,x)$, `kap P X q` is $\Phi(q)$, `wexp X q v x T` is $e^{-qT+v(x+X_T)}\mathbf 1_{T<\infty}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options, Ann. Appl. Probab. 14(1), 215-238, https://arxiv.org/abs/math/0402034, Theorem 1, p. 220 (proof, Section 4)

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004.Markov92562e40

namespace Avram2004.EX

theorem S_C_region {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {s x k u v : ℝ} (hxs : x ≤ s) (hk : 0 < k) (hu : 0 < u)
    (hv0 : 0 ≤ v) (hvk : v < kap P X u) :
    Integrable (Exit.exitFunctional s x X k u v) P ∧
    ∫ ω, Exit.exitFunctional s x X k u v ω ∂P = RHSu P X u v k (s - x) := by sorry

end Avram2004.EX
