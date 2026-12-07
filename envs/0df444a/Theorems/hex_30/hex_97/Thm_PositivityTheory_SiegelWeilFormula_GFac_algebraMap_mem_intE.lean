-- Prove2me | Theorems.hex_30.hex_97.Thm_PositivityTheory_SiegelWeilFormula_GFac_algebraMap_mem_intE
-- name    : PositivityTheory.SiegelWeilFormula.GFac.algebraMap_mem_intE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:37:20.167397+00:00
-- url     : https://prove2.me/theorems/3097d15b-d59f-58da-97a2-2db21d934791
-- title:
--   GFac: algebra Map mem int E
-- statement:
--   The GFac construction uses the algebra Map mem int E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/AlgebraMapMemIntE.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/AlgebraMapMemIntE.lean#L45-L50

import Definitions.hex_d5.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_MeasurableSetUH
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTraceSupportedAtSplitPlace
import Definitions.hex_f6.hex_fc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_AlgebraMapMemIntE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open PositivityTheory.SiegelWeilFormula.Gen
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH)
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.GFac.algebraMap_mem_intE {d : ℕ} (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
    (h1 : (1 : Fv F v ⊗[F] E) ∈ intE bs v) {r : Fv F v} (hr : r ∈ v.adicCompletionIntegers F) :
    algebraMap (Fv F v) (Fv F v ⊗[F] E) r ∈ intE bs v := by sorry
