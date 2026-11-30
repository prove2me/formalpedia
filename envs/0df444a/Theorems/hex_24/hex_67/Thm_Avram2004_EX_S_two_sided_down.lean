-- Prove2me | Theorems.hex_24.hex_67.Thm_Avram2004_EX_S_two_sided_down
-- name    : Avram2004.EX.S_two_sided_down
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:39.948697+00:00
-- url     : https://prove2.me/theorems/24672fc8-073f-5f94-aa3d-dd04ff5612ba
-- title:
--   Weighted two-sided exit below, $q>0$
-- statement:
--   Throughout, $X=(X_t)_{t\ge0}$ is a spectrally negative Lévy process on a probability space $(\Omega,\mathcal F,P)$ (a Lévy process with no positive jumps and non-monotone paths), Lévy with respect to a filtration $(\mathcal F_t)$, with Laplace exponent $\psi(\beta)=\log E[e^{\beta X_1}]$ and right inverse $\Phi(q)=\sup\{\beta\ge0:\psi(\beta)=q\}$. $W^{(q)}$ denotes the $q$-scale function ($W^{(q)}=0$ on $(-\infty,0)$ and $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx=1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$), and for the process started at $x$, $T_a^-=\inf\{t>0:x+X_t\le a\}$ and $T_b^+=\inf\{t>0:x+X_t\ge b\}$ (with $\inf\emptyset=\infty$). We write $Z^{(q)}_v$-type functions as $\mathcal Z(q,v,x)=e^{vx}\bigl(1+(q-\psi(v))\int_0^x e^{-vy}W^{(q)}(y)\,dy\bigr)$.
--
--   For $q>0$, $0\le v<\Phi(q)$ and $a<x<b$, the variable $e^{-qT_a^-+v(x+X_{T_a^-})}\mathbf 1_{T_a^-<T_b^+}$ is integrable and
--
--   $$E_x\bigl[e^{-qT_a^-+vX_{T_a^-}};T_a^-<T_b^+\bigr]=e^{va}\Bigl(\mathcal Z(q,v,x-a)-W^{(q)}(x-a)\frac{\mathcal Z(q,v,b-a)}{W^{(q)}(b-a)}\Bigr).$$
--
--   For $v=0$ this is (10); in general it is the untilted form of (15).
--
--   **Formalization Note** This is one of the intermediate lemmas of a decomposition of Theorem 1 of the paper; `WW P X q` is $W^{(q)}$, `ZZ P X q v x` is $\mathcal Z(q,v,x)$, `kap P X q` is $\Phi(q)$, `wexp X q v x T` is $e^{-qT+v(x+X_T)}\mathbf 1_{T<\infty}$.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options, Ann. Appl. Probab. 14(1), 215-238, https://arxiv.org/abs/math/0402034, Proposition 1, (10) and (15), p. 219-220

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004.Markov92562e40

namespace Avram2004.EX

theorem S_two_sided_down {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v a b x : ℝ} (hq : 0 < q) (hv0 : 0 ≤ v) (hvk : v < kap P X q) (hax : a < x) (hxb : x < b) :
    Integrable (fun ω => if Exit.Tminus x X a ω < Exit.Tplus x X b ω
      then wexp X q v x (Exit.Tminus x X a ω) ω else 0) P ∧
    ∫ ω, (if Exit.Tminus x X a ω < Exit.Tplus x X b ω
      then wexp X q v x (Exit.Tminus x X a ω) ω else 0) ∂P =
      Real.exp (v * a) * (ZZ P X q v (x - a) -
        WW P X q (x - a) * ZZ P X q v (b - a) / WW P X q (b - a)) := by sorry

end Avram2004.EX
