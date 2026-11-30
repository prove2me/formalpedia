-- Prove2me | Theorems.hex_43.hex_97.Thm_P2M_GroundTheory_Arith_SchemeCoh_subsingleton_H__of_restrict_e5a01cb536c1
-- name    : P2M_GroundTheory_Arith_SchemeCoh_subsingleton_H__of_restrict_e5a01cb536c1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:43:12.986437+00:00
-- url     : https://prove2.me/theorems/43977709-7c55-5f93-84d1-dd8c4913cbf3
-- title:
--   P2 M Ground Theory Arith Scheme Coh subsingleton H  of restrict e5a01cb536c1: P2 M Ground Theory Arith Scheme Coh subsingleton H  of restrict e5a01cb536c1
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh subsingleton H  of restrict e5a01cb536c1 construction uses the P2 M Ground Theory Arith Scheme Coh subsingleton H  of restrict e5a01cb536c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SheafHEquiv.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SheafHEquiv.lean#L94-L97

import Mathlib
import Definitions.hex_2c.hex_e6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHOver
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_42.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SheafHEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Limits Opposite Abelian TopologicalSpace AlgebraicGeometry
universe w' v u
noncomputable section
variable {X : Scheme.{u}} (U : X.Opens)
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf ((Opens.grothendieckTopology X.toTopCat).over U) AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology U.toScheme.toTopCat) AddCommGrpCat.{u})]

theorem P2M_GroundTheory_Arith_SchemeCoh_subsingleton_H__of_restrict_e5a01cb536c1 (F : X.Modules) (n : ℕ)
    [h : Subsingleton (Sheaf.H.{w'} (modulesAb (F.restrict U.ι)) n)] :
    Subsingleton ((modulesAb F).H' n U) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«subsingleton_H'_of_restrict» := P2M_GroundTheory_Arith_SchemeCoh_subsingleton_H__of_restrict_e5a01cb536c1
