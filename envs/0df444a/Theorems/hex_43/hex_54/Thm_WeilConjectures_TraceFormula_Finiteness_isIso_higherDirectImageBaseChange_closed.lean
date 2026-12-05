-- Prove2me | Theorems.hex_43.hex_54.Thm_WeilConjectures_TraceFormula_Finiteness_isIso_higherDirectImageBaseChange_closed
-- name    : WeilConjectures.TraceFormula.Finiteness.isIso_higherDirectImageBaseChange_closed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:25.523334+00:00
-- url     : https://prove2.me/theorems/43542503-fb57-58db-96ea-8dc33bec784a
-- title:
--   Higher direct images of the projective line commute with closed base change
-- statement:
--   Let $K$ be perfect, $A$ of finite type over $K$ and $A\to A'$ surjective. For every torsion sheaf $G$ on $\mathbb P^1_A$ and every $q$, the base change map $g^*R^q\pi_*G\to R^q\pi'_*(g'^*G)$ is an isomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ULift.algebra'
open ProLim
variable (K : Type) [Field K] [PerfectField K] {A A' : Type} [CommRing A] [CommRing A']
  [Algebra A A'] [Algebra K A] [Algebra.FiniteType K A]
  (hA : Function.Surjective (algebraMap A A'))
include K hA

theorem WeilConjectures.TraceFormula.Finiteness.isIso_higherDirectImageBaseChange_closed (q : ℕ) (G : SmallEtaleAbelianSheaf (P1 A))
    (hG : HenselPair.IsTorsionSheaf G) :
    IsIso (higherDirectImageBaseChange (P1.isPullback_bcMap A A') q G) := by sorry
