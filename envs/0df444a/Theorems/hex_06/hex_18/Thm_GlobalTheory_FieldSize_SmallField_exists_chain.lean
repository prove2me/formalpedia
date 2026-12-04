-- Prove2me | Theorems.hex_06.hex_18.Thm_GlobalTheory_FieldSize_SmallField_exists_chain
-- name    : GlobalTheory.FieldSize.SmallField.exists_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:58:42.586267+00:00
-- url     : https://prove2.me/theorems/0618120b-4200-551f-b408-6eeee40ede22
-- title:
--   Small Field: exists chain
-- statement:
--   The Small Field construction uses the exists chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsRichSmall.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsRichSmall.lean#L60-L74

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_b6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogClassNumberLeLogAbsDiscrDiv
import Definitions.hex_d7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipalStatement
import Definitions.hex_c3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzAdjoinRootOfUnity
import Definitions.hex_1b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzFieldRangeEmbedding
import Definitions.hex_f9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSizeStatement
import Definitions.hex_e9.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsImagQuadraticHostStatement
import Definitions.hex_a2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotoneStatement
import Definitions.hex_77.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SumSizesLeRingPolynomial
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HostXiOrderBoundsStatement
import Definitions.hex_d4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAddStatement
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeWeberRay
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRichSmall
import Theorems.hex_0b.hex_b1.Thm_GlobalTheory_FieldSize_Capit_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.SmallField

theorem GlobalTheory.FieldSize.SmallField.exists_chain (Q : ℕ → IntermediateField ℚ ℂ → Prop) (c : ℝ) (F : IntermediateField ℚ ℂ) (a : ℝ) (h : Sz F a a)
    (step : ∀ j (G : IntermediateField ℚ ℂ) (b : ℝ), F ≤ G → Sz G b b → ∃ G' : IntermediateField ℚ ℂ, G ≤ G' ∧
      Sz G' (b + c) (b + c) ∧ ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → G' ≤ K → Q j K) (m : ℕ) :
    ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ Sz F' (a + m * c) (a + m * c) ∧
      ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → F' ≤ K → ∀ j, 1 ≤ j → j ≤ m → Q j K := by sorry
