-- Prove2me | Theorems.hex_39.hex_c7.Thm_GlobalTheory_WeylFourier_weyl_hasOp
-- name    : GlobalTheory.WeylFourier.weyl_hasOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:54:51.484071+00:00
-- url     : https://prove2.me/theorems/39c75351-69c5-5716-8d03-4cc3a051961f
-- title:
--   Weyl Fourier: weyl has Op
-- statement:
--   The Weyl Fourier construction uses the weyl has Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylElementHasRationalWeilOperatorAdelicFourier.lean#L218-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylElementHasRationalWeilOperatorAdelicFourier.lean#L218-L298

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocalStatement
import Definitions.hex_cd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierBijOnSchwartzBruhatFinitePlaceStatement
import Definitions.hex_f0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointsIndicatorFourierSelfUnramifiedStatement
import Definitions.hex_80.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanSchwartzTraceFourierBijectiveStatement
import Definitions.hex_fc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicPureTensorEqProductLocalStatement
import Definitions.hex_8d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPoissonSummationAnyHaarStatement
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnramifiedAwayDifferent
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_e4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementHasRationalWeilOperatorAdelicFourier
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.WeylFourier
open scoped Classical

theorem GlobalTheory.WeylFourier.weyl_hasOp : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    HasOp ψ (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) F) := by sorry
