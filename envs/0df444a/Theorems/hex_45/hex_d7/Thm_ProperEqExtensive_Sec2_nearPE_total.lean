-- Prove2me | Theorems.hex_45.hex_d7.Thm_ProperEqExtensive_Sec2_nearPE_total
-- name    : ProperEqExtensive.Sec2.nearPE_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:22:42.139963+00:00
-- url     : https://prove2.me/theorems/45d751bd-e82b-566d-ac03-56505f4fb5d9
-- title:
--   The $\delta$-near proper equilibrium search problem is total
-- statement:
--   For any class $C$ of extensive-form games, the search problem of Section 2.2.2 — given a game $\Gamma\in C$ and a rational $\delta>0$, output a rational profile within Euclidean distance $\delta$ of an exact normal-form proper equilibrium of $\Gamma$ — is **total**: every input has at least one valid output. Formally, for every input string $c$ the solution set is nonempty: either $c$ does not encode a valid instance (then every output is accepted), or $c=\langle\Gamma,\delta\rangle$ and there are a rational profile $q$ and a normal-form proper equilibrium $x^\ast$ of $\Gamma$ with
--
--   $$\operatorname{dist}(q,x^\ast)\le\delta .$$
--
--   Totality is the prerequisite for placing the problem in classes of total search problems (TFNP and its subclasses PLS, CLS, PPAD, FIXP$_a$), which is the subject of Theorem 5.7. It combines the existence of normal-form proper equilibria (Myerson's theorem, in the extensive-form setting) with density of rational profiles.
--
--   **Formalization Note** The problem is `nearPEProblem C`; inputs are bit strings `Γ.enc ++ encRat δ` and outputs `Γ.encProfile q`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.2, p. 6 (PDF p. 8): the delta-near normal-form proper equilibrium problem; Theorem 5.7 (membership in total search classes).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem nearPE_total (C : EFG → Prop) (c : List Bool) : (nearPEProblem C c).Nonempty := by sorry

end ProperEqExtensive.Sec2
