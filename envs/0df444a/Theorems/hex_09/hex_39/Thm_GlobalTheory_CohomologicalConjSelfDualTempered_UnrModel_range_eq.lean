-- Prove2me | Theorems.hex_09.hex_39.Thm_GlobalTheory_CohomologicalConjSelfDualTempered_UnrModel_range_eq
-- name    : GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.range_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:05.008135+00:00
-- url     : https://prove2.me/theorems/09395f3b-8750-52b6-84c8-6d9714c6b266
-- title:
--   Unr Model: range eq
-- statement:
--   The Unr Model construction uses the range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedGLOfHasSatGL.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedGLOfHasSatGL.lean#L19-L21

import Mathlib
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomologicalCsdTemperedUnrOfFull
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_66.hex_66.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedGLOfHasSatGL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CohomologicalConjSelfDualTempered GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.range_eq {K : Type} [Field K] {A B : Subring K} (h : A = B) (n : ℕ) :
    (Formalism.UG.bc (n := Fin n) B.subtype).range = (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap A K)).range := by sorry
