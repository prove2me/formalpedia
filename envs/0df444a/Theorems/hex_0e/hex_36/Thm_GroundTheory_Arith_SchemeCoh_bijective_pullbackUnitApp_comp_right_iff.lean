-- Prove2me | Theorems.hex_0e.hex_36.Thm_GroundTheory_Arith_SchemeCoh_bijective_pullbackUnitApp_comp_right_iff
-- name    : GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_comp_right_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:24:34.258509+00:00
-- url     : https://prove2.me/theorems/0e36d4e3-2ac7-40b5-89bb-9aa25fe0e24f
-- title:
--   Scheme Coh: bijective pullback Unit App comp right iff
-- statement:
--   The Scheme Coh construction uses the bijective pullback Unit App comp right iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackUnit.lean#L119-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackUnit.lean#L119-L132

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

theorem GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_comp_right_iff (g : V ⟶ T) (h : T ⟶ U) [IsOpenImmersion h]
    (N : U.Modules) (O : U.Opens) (hO : O ≤ h.opensRange) :
    Function.Bijective (Etale.pullbackUnitApp (g ≫ h) N O) ↔
      Function.Bijective (Etale.pullbackUnitApp g ((Scheme.Modules.pullback h).obj N) (h ⁻¹ᵁ O)) := by sorry
