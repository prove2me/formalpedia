-- Prove2me | Theorems.hex_25.hex_89.Thm_GlobalTheory_HeckeExtend_incAF_algebraMap
-- name    : GlobalTheory.HeckeExtend.incAF_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:18:30.977481+00:00
-- url     : https://prove2.me/theorems/2589b73c-afd9-5fb8-9986-763bb8753939
-- title:
--   Hecke Extend: inc AF algebra Map
-- statement:
--   The Hecke Extend construction uses the inc AF algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHeckeCharacterExtendingBaseCharacte.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHeckeCharacterExtendingBaseCharacte.lean#L48-L51

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_5e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInfStatement
import Definitions.hex_0f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSmulMemAdelesFiniteMultipleOfTensorCongruStatement
import Definitions.hex_67.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiplesStatement
import Definitions.hex_db.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinityStatement
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerOfAlgebraMapMemAdelesFiniteMultipleStatement
import Definitions.hex_7b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatLeFourOfDvdOfEmbeddingsLeFourStatement
import Definitions.hex_2b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedFieldStatement
import Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeExtend.incAF_algebraMap (y : F) :
    incAF F E (algebraMap F E y) = algebraMap (AF F) (AF F ⊗[F] E) (algebraMap F (AF F) y) := by sorry
