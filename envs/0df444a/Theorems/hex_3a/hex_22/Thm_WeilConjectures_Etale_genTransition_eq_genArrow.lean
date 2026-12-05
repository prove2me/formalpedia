-- Prove2me | Theorems.hex_3a.hex_22.Thm_WeilConjectures_Etale_genTransition_eq_genArrow
-- name    : WeilConjectures.Etale.genTransition_eq_genArrow
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:09.997447+00:00
-- url     : https://prove2.me/theorems/3a2296a3-95b7-5af1-a9b9-4e75bc205e98
-- title:
--   The transitions are generator maps
-- statement:
--   For étale $a:V\to U$, $b:W\to V$ and $N$, the transition $(ba)_!(\mathbb Z/N)\to a_!(\mathbb Z/N)$ (`genTransition`) is the generator map of the arrow $b$ of $U_{\text{ét}}$.
--   For an étale $Q\to X$, $G(Q)=Q_!(\mathbb Z/N)$ (`genSheaf Q N`) has the canonical section `eSec Q N`; for $f:Q\to R$ over $X$, `genArrow f N` $:G(Q)\to G(R)$ is the map sending the canonical section of $Q$ to the restriction of that of $R$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.8, p. 266. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_7f.Def_WeilConjectures_Etale_GenArrow
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.TraceFK
universe u
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.genTransition_eq_genArrow {W V U : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b]
    (N : ℕ) :
    genTransition a b (zmodAb N) = genArrow (genTransitionSiteArrow a b) N := by sorry
