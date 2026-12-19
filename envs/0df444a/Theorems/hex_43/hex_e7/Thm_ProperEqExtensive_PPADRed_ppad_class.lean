-- Prove2me | Theorems.hex_43.hex_e7.Thm_ProperEqExtensive_PPADRed_ppad_class
-- name    : ProperEqExtensive.PPADRed.ppad_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:30.312489+00:00
-- url     : https://prove2.me/theorems/43e7f4d1-67c9-582b-9e07-e4cd6e5bf37e
-- title:
--   Near proper equilibria of any subclass of polymatrix games reduce to PPAD
-- statement:
--   PPAD membership of near proper equilibria for every subclass of polymatrix games.
--
--   Let $\mathcal C$ be any class of extensive-form games all of which are polymatrix games. Then the problem of computing a $\delta$-near normal-form proper equilibrium of a game in $\mathcal C$ polynomial-time reduces to the PPAD problem (exact rational fixed points of piecewise linear arithmetic circuits $f:[0,1]^n\to[0,1]^n$, Definition 2.8):
--
--   $$
--   \mathrm{NearPE}(\mathcal C)\;\le_{\mathrm{p}}\;\mathrm{PPAD}.
--   $$
--
--   An input of $\mathrm{NearPE}(\mathcal C)$ is a game $\Gamma\in\mathcal C$ together with a rational $\delta>0$, and a solution is a rational profile within Euclidean distance $\delta$ of an exact normal-form proper equilibrium. Strings that encode no such input have every string as a solution.
--
--   This is the form of Theorem 5.7(2) that is used in Theorem 5.7(4), where $\mathcal C$ is the class of polymatrix potential games. The reduction of Theorem 5.7(2) builds the circuit from the game alone and returns an exact proper equilibrium, so it also solves the near version for every subclass.
--
--   **Formalization Note** `SearchReduces` is the paper's polynomial-time search reduction without solution verification (Remark 2.9). The game code is separated from the code of $\delta$ by a polynomial-time prefix parser.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(2) and (4), PDF pp. 17-18

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

theorem ppad_class (C : EFG → Prop) (hC : ∀ Γ, C Γ → Γ.IsPolymatrix) :
    SearchReduces (nearPEProblem C) ppadProblem := by sorry

end ProperEqExtensive.PPADRed
