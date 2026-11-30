-- Prove2me | Theorems.hex_38.hex_23.Thm_Avram2004_EX_S_tilt
-- name    : Avram2004.EX.S_tilt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:19.883429+00:00
-- url     : https://prove2.me/theorems/38233c53-4c3b-5b35-9b9e-1a2e09a3ea87
-- title:
--   Remark 4: scale functions under exponential tilting
-- statement:
--   Throughout, $X=(X_t)_{t\ge0}$ is a spectrally negative Lévy process on a probability space $(\Omega,\mathcal F,P)$ (a Lévy process with no positive jumps and non-monotone paths), Lévy with respect to a filtration $(\mathcal F_t)$, with Laplace exponent $\psi(\beta)=\log E[e^{\beta X_1}]$ and right inverse $\Phi(q)=\sup\{\beta\ge0:\psi(\beta)=q\}$. $W^{(q)}$ denotes the $q$-scale function ($W^{(q)}=0$ on $(-\infty,0)$ and $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx=1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$), and for the process started at $x$, $T_a^-=\inf\{t>0:x+X_t\le a\}$ and $T_b^+=\inf\{t>0:x+X_t\ge b\}$ (with $\inf\emptyset=\infty$). We write $Z^{(q)}_v$-type functions as $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$.
--
--   Let $u\ge0$ and let $v$ satisfy $E[e^{vX_1}]<\infty$; put $p=u-\psi(v)$. Then for every $x$,
--
--   $$W_v^{(p)}(x)=e^{-vx}W^{(u)}(x),\qquad Z_v^{(p)}(x)=e^{-vx}\mathcal Z(u,v,x),$$
--
--   where $W_v^{(p)},Z_v^{(p)}$ are the scale functions of $X$ under the Esscher-tilted measure $P^v$.
--
--   **Formalization Note** This is one of the intermediate lemmas of a decomposition of Theorem 1 of the paper; `WW P X q` is $W^{(q)}$, `ZZ P X q v x` is $\mathcal Z(q,v,x)$, `kap P X q` is $\Phi(q)$, `wexp X q v x T` is $e^{-qT+v(x+X_T)}\mathbf 1_{T<\infty}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options, Ann. Appl. Probab. 14(1), 215-238, https://arxiv.org/abs/math/0402034, Remark 4, p. 218

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004.Markov92562e40

namespace Avram2004.EX

theorem S_tilt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {u v : ℝ} (hu : 0 ≤ u) (hv : Integrable (fun ω => Real.exp (v * X 1 ω)) P) (x : ℝ) :
    Shared.W P X v (u - Shared.psi P X v) x = Real.exp (-(v * x)) * WW P X u x ∧
    Shared.Z P X v (u - Shared.psi P X v) x = Real.exp (-(v * x)) * ZZ P X u v x := by sorry

end Avram2004.EX
