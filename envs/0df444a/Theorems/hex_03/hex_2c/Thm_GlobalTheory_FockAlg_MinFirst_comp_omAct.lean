-- Prove2me | Theorems.hex_03.hex_2c.Thm_GlobalTheory_FockAlg_MinFirst_comp_omAct
-- name    : GlobalTheory.FockAlg.MinFirst.comp_omAct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:21:22.223587+00:00
-- url     : https://prove2.me/theorems/032ca147-8ca6-5531-a027-6eec0b318b59
-- title:
--   Min First: comp om Act
-- statement:
--   The Min First construction uses the comp om Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinFirst.lean#L200-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinFirst.lean#L200-L214

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_4a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeLeOfHomogeneousFockWeightVector
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_43.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmEFormAndDegree
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
variable {p q r s : ℕ}

theorem GlobalTheory.FockAlg.MinFirst.comp_omAct (Z : Matrix (Ln p q r s) (Ln p q r s) ℂ) {d e : ℕ} (he : d + 2 < e)
    {P : Pol p q r s} (hP : P ∈ homog (Ix p q × Ix r s) d) :
    homogeneousComponent e (omAct p q r s Z P) = 0 := by sorry
