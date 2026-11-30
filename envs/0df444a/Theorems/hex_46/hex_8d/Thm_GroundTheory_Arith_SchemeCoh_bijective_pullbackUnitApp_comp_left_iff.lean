-- Prove2me | Theorems.hex_46.hex_8d.Thm_GroundTheory_Arith_SchemeCoh_bijective_pullbackUnitApp_comp_left_iff
-- name    : GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_comp_left_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:18:04.52305+00:00
-- url     : https://prove2.me/theorems/468d4e2e-f24d-5659-9492-45e569327f44
-- title:
--   Scheme Coh: bijective pullback Unit App comp left iff
-- statement:
--   The Scheme Coh construction uses the bijective pullback Unit App comp left iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackUnit.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackUnit.lean#L104-L117

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {V T U : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_comp_left_iff (f : V ⟶ T) [IsOpenImmersion f] (g : T ⟶ U)
    (N : U.Modules) (O : U.Opens) (hO : g ⁻¹ᵁ O ≤ f.opensRange) :
    Function.Bijective (Etale.pullbackUnitApp (f ≫ g) N O) ↔
      Function.Bijective (Etale.pullbackUnitApp g N O) := by sorry
