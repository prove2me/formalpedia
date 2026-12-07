-- Prove2me | Theorems.hex_47.hex_87.Thm_GlobalTheory_IdeleLogHom_eq_zero_of_mem_normOne
-- name    : GlobalTheory.IdeleLogHom.eq_zero_of_mem_normOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:39:32.885572+00:00
-- url     : https://prove2.me/theorems/47875508-cdd8-519b-b2c8-abbb27df8c12
-- title:
--   Idele Log Hom: eq zero of mem norm One
-- statement:
--   The Idele Log Hom construction uses the eq zero of mem norm One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLogHomIsMultipleOfLogAbs.lean#L79-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLogHomIsMultipleOfLogAbs.lean#L79-L94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_0b.hex_b2.Def_GroundTheory_GlobalFields_Adele_BaseChange
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
open scoped GroundTheory.Global.AdeleBaseChange NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.IdeleLogHom
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.IdeleLogHom.eq_zero_of_mem_normOne (ψ : IdeleGroup E → ℂ) (hψ : Continuous ψ) (hadd : ∀ s t, ψ (s * t) = ψ s + ψ t)
    (hE : ∀ γ : Eˣ, ψ (IdeleGroup.diagonal E γ) = 0) {y : IdeleGroup E} (hy : y ∈ IdeleGroup.normOneSubgroup E) :
    ψ y = 0 := by sorry
