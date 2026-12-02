-- Prove2me | Theorems.hex_14.hex_d3.Thm_GL2QFT_Circuits_shorDlog_frequencyMass
-- name    : GL2QFT.Circuits.shorDlog_frequencyMass
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T16:09:39.012224+00:00
-- url     : https://prove2.me/theorems/14d369fc-7e40-5766-ab91-bee0fd28515b
-- title:
--   Exact Fourier frequency law for a cyclic power-product oracle
-- statement:
--   Let $N\geq1$ and fix $d\in\mathbb Z/N\mathbb Z$. Prepare two independent uniform exponent registers, record $a+db$ in a third register, and apply the normalized cyclic Fourier transform to the first two registers. After summing over the third register, the two observed frequencies satisfy
--
--   $$
--   \Pr[(U,V)=(u,v)]=
--   \begin{cases}
--   1/N,&v=ud\pmod N,\\
--   0,&\text{otherwise}.
--   \end{cases}
--   $$
--
--   Thus one ideal trial supplies a uniform linear congruence for the discrete logarithm, including when $N$ is composite.
-- source:
--   Childs and van Dam, Quantum algorithms for algebraic problems, §IV.B.2, Algorithm 3, steps 3–7 and equations (37)–(41), https://arxiv.org/pdf/0812.0380#page=10. The coordinate order follows the toolbox oracle a + db.

import Definitions.hex_80.hex_cd.Def_GL2QFT_Circuits_ShorFourierSampling

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.ShorSampling

theorem GL2QFT.Circuits.shorDlog_frequencyMass (N : ℕ) [NeZero N] (d u v : ZMod N) :
    frequencyMass d u v = if v = u * d then (N : ℝ)⁻¹ else 0 := by sorry
