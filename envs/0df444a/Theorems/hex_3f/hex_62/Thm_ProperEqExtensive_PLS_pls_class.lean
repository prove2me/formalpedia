-- Prove2me | Theorems.hex_3f.hex_62.Thm_ProperEqExtensive_PLS_pls_class
-- name    : ProperEqExtensive.PLS.pls_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:30.301158+00:00
-- url     : https://prove2.me/theorems/3f624a26-2d43-547e-bfe7-9448c46f7698
-- title:
--   Near proper equilibria of any subclass of potential games reduce to LocalOpt
-- statement:
--   PLS membership of near proper equilibria for every subclass of potential games.
--
--   Let $\mathcal C$ be any class of extensive-form games in which every game has an exact potential. Then the problem of computing a $\delta$-near normal-form proper equilibrium of a game in $\mathcal C$ polynomial-time reduces to LocalOpt:
--
--   $$
--   \mathrm{NearPE}(\mathcal C)\;\le_{\mathrm{p}}\;\mathrm{LocalOpt}.
--   $$
--
--   Here an input of $\mathrm{NearPE}(\mathcal C)$ is a game $\Gamma\in\mathcal C$ together with a rational $\delta>0$, and a solution is a rational profile within Euclidean distance $\delta$ of an exact normal-form proper equilibrium; strings that encode no such input have every string as a solution.
--
--   For $\mathcal C$ the class of all potential games this is Theorem 5.7(3). The statement for an arbitrary subclass is what is used in Theorem 5.7(4), where $\mathcal C$ is the class of polymatrix potential games. Because inputs outside $\mathcal C$ are unconstrained, the reduction of Theorem 5.7(3) serves every subclass unchanged.
--
--   **Formalization Note** `SearchReduces` is the paper's polynomial-time search reduction without solution verification (Remark 2.9), and `localOptProblem` is the circuit form of LocalOpt (Johnson–Papadimitriou–Yannakakis).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3)-(4), PDF pp. 17-18

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PLS

open ProperEqExtensive

theorem pls_class (C : EFG → Prop) (hC : ∀ Γ, C Γ → Γ.IsPotential) :
    SearchReduces (nearPEProblem C) localOptProblem := by sorry

end ProperEqExtensive.PLS
