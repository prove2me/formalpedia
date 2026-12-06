-- Prove2me | Theorems.hex_3d.hex_a8.Thm_GlobalTheory_RealLift_CharTrace_prod_char
-- name    : GlobalTheory.RealLift.CharTrace.prod_char
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:08:56.655983+00:00
-- url     : https://prove2.me/theorems/3da88275-0de0-5d8f-b11e-cd1b7a50018e
-- title:
--   Char Trace: prod char
-- statement:
--   The Char Trace construction uses the prod char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanFrameCharacterFactorization.lean#L163-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanFrameCharacterFactorization.lean#L163-L214

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_82.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarDecompositionIndefiniteUnitaryStatement
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterMaximalCompactDetPowStatement
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotationStatement
import Definitions.hex_02.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCayleyTwoIZpowEqOneForallStatement
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFrameCharacterFactorization
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.CharTrace
open scoped Matrix
open GlobalTheory.RealLift.OneParam
variable {R S : ℕ}

theorem GlobalTheory.RealLift.CharTrace.prod_char {ι : Type} [Fintype ι] [DecidableEq ι] (χ : (ι → Mat R S) → ℂ)
    (hmul : ∀ g h : ι → Mat R S, (∀ w, (g w)ᴴ * Jm R S * g w = Jm R S) → (∀ w, (h w)ᴴ * Jm R S * h w = Jm R S) →
      χ (g * h) = χ g * χ h)
    (hc : ContinuousOn χ {g | ∀ w, (g w)ᴴ * Jm R S * g w = Jm R S})
    (hne : ∀ g : ι → Mat R S, (∀ w, (g w)ᴴ * Jm R S * g w = Jm R S) → χ g ≠ 0) :
    ∃ n : ι → ℤ, ∀ g : ι → Mat R S, (∀ w, (g w)ᴴ * Jm R S * g w = Jm R S) → χ g = ∏ w, (g w).det ^ n w := by sorry
