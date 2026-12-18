-- Prove2me | Theorems.hex_14.hex_6a.Thm_ProperEqExtensive_L41_lp4_feasible
-- name    : ProperEqExtensive.L41.lp4_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:01:36.39085+00:00
-- url     : https://prove2.me/theorems/146abfe9-a418-5226-88c3-657c06f947da
-- title:
--   LP (4) is feasible for every $\varepsilon\in(0,1]$
-- statement:
--   Let $X\subset\mathbb R^{\Sigma}$ be the sequence-form strategy polytope of a tree-form decision problem with $d=|\Sigma|$ sequences, let $u\in\mathbb R^{\Sigma}$ be a utility vector, and for each sequence $\sigma$ let
--
--   $$u^*(\sigma)=\max\{\langle x,u\rangle : x\in X,\ x[\sigma]=1\}$$
--
--   be the best value attainable while playing to $\sigma$ (LP (3)). Then for every $\varepsilon\in(0,1]$ the system LP (4) is feasible: there is $x\in X$ with
--
--   $$x[\sigma]\ge\left(\frac{\varepsilon}{2}\right)^{d}\ \text{ for all }\sigma,\qquad x[\sigma]\le\varepsilon\,x[\sigma']\ \text{ whenever } u^*(\sigma)<u^*(\sigma').$$
--
--   That is, an $\varepsilon$-sequentially proper best response in the LP (4) convention exists for every $\varepsilon\in(0,1]$. Lemma 4.1 of the paper establishes this only for $\varepsilon\in(0,2/3]$, while the proof of Lemma 5.4 uses LP (4) for every $\varepsilon>0$. This result closes the gap on $(2/3,1]$, and its construction works uniformly on $(0,1]$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), LP (4) and Lemma 4.1, p. 10 (PDF p. 12); used for every ε>0 in the proof of Lemma 5.4, p. 14 (PDF p. 16).

import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L41

open ProperEqExtensive

theorem lp4_feasible (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x : Fin T.m → ℝ, T.IsSeqProperBRFloor u ε x := by sorry

end ProperEqExtensive.L41
