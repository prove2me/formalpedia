-- Prove2me | Theorems.hex_40.hex_45.Thm_ProperEqExtensive_T57_fixpa_reduction
-- name    : ProperEqExtensive.T57.fixpa_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:57.419293+00:00
-- url     : https://prove2.me/theorems/4045b70b-0e66-5e61-9b8b-44ab270fd523
-- title:
--   Theorem 5.7 (1): near proper equilibria of extensive-form games reduce to FIXP_a
-- statement:
--   The problem of computing a $\delta$-near normal-form proper equilibrium of a general extensive-form game polynomial-time reduces to the FIXP$_a$ problem (Definition 2.7): from $(\Gamma,\delta)$ one computes in polynomial time an arithmetic circuit $f : [0,1]^n \to [0,1]^n$ (gates $+,-,\times,\max,\min$, rational constants) and a precision $\delta' > 0$, and from every rational point within distance $\delta'$ of a fixed point of $f$ one computes in polynomial time a rational profile within distance $\delta$ of a normal-form proper equilibrium of $\Gamma$.
--
--   Together with totality this is clause (1) of Theorem 5.7.
--
--   **Formalization Note** Search problems, reductions and the classes are those of the mission's definition files: a reduction is a pair of polynomial-time (one-tape Turing machine) maps $P$, $P'$ such that $P'(x,y)$ is a solution of $x$ whenever $y$ is a solution of $P(x)$; no efficient verification of solutions is required (Remark 2.9).
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (1), p. 15 (PDF p. 17); proof: Lemmas 5.4 and 5.6, pp. 14-15

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem fixpa_reduction : SearchReduces (nearPEProblem fun _ => True) fixpaProblem := by sorry

end ProperEqExtensive.T57
