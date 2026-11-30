-- Prove2me | Theorems.hex_2f.hex_22.Thm_P2M_GlobalTheory_Ker_MovLev_idem_int__1cc61f610a8e
-- name    : P2M_GlobalTheory_Ker_MovLev_idem_int__1cc61f610a8e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:13:25.514072+00:00
-- url     : https://prove2.me/theorems/2f22e2f3-9735-5bd7-a5b2-9c7d7c8b2554
-- title:
--   P2 M Global Theory Ker Mov Lev idem int  1cc61f610a8e: P2 M Global Theory Ker Mov Lev idem int  1cc61f610a8e
-- statement:
--   The P2 M Global Theory Ker Mov Lev idem int  1cc61f610a8e construction uses the P2 M Global Theory Ker Mov Lev idem int  1cc61f610a8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L56-L57

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (Af singleV)
open scoped TensorProduct Matrix Classical
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_Ker_MovLev_idem_int__1cc61f610a8e (I : Ideal (𝓞 F)) (v : HeightOneSpectrum (𝓞 F)) :
    (1 - idem I) v ∈ v.adicCompletionIntegers F := by sorry

alias «GlobalTheory».«Ker».«MovLev».«idem_int'» := P2M_GlobalTheory_Ker_MovLev_idem_int__1cc61f610a8e
