-- Prove2me | Theorems.hex_31.hex_60.Thm_PositivityTheory_SiegelWeilFormula_GFac_eq_sum_tmul
-- name    : PositivityTheory.SiegelWeilFormula.GFac.eq_sum_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:38:30.133174+00:00
-- url     : https://prove2.me/theorems/31609363-cb14-594d-9a64-18536fd6dc11
-- title:
--   GFac: eq sum tmul
-- statement:
--   The GFac construction uses the eq sum tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/AlgebraMapMemIntE.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/AlgebraMapMemIntE.lean#L56-L59

import Definitions.hex_d5.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_MeasurableSetUH
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTraceSupportedAtSplitPlace
import Definitions.hex_f6.hex_fc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_AlgebraMapMemIntE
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

theorem PositivityTheory.SiegelWeilFormula.GFac.eq_sum_tmul {d : ℕ} (bs : Module.Basis (Fin d) F E) (R : Type) [CommRing R] [Algebra F R] (e : R ⊗[F] E) :
    e = ∑ k, (Algebra.TensorProduct.basis R bs).repr e k ⊗ₜ[F] bs k := by sorry
