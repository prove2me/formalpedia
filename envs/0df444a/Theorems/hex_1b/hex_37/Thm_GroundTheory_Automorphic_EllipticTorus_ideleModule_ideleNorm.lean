-- Prove2me | Theorems.hex_1b.hex_37.Thm_GroundTheory_Automorphic_EllipticTorus_ideleModule_ideleNorm
-- name    : GroundTheory.Automorphic.EllipticTorus.ideleModule_ideleNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:39:28.261113+00:00
-- url     : https://prove2.me/theorems/1b37719a-29ed-5811-8c44-38a96e8b3a54
-- title:
--   Elliptic Torus: idele Module idele Norm
-- statement:
--   The Elliptic Torus construction uses the idele Module idele Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/EllipticTorusNorm.lean#L93-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/EllipticTorusNorm.lean#L93-L114

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
open GroundTheory.Automorphic.EllipticTorus
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Automorphic.EllipticTorus.ideleModule_ideleNorm (x : IdeleGroup L) :
    IdeleGroup.ideleModule K (ideleNorm K L x) = IdeleGroup.ideleModule L x := by sorry
