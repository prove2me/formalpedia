-- Prove2me | Theorems.hex_25.hex_3f.Thm_GlobalTheory_SqfreeCuspProd_isCuspProdChar_of_squarefree
-- name    : GlobalTheory.SqfreeCuspProd.isCuspProdChar_of_squarefree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:01:13.617565+00:00
-- url     : https://prove2.me/theorems/253f2ddd-fc28-5913-bee9-8324571f3647
-- title:
--   Sqfree Cusp Prod: is Cusp Prod Char of squarefree
-- statement:
--   The Sqfree Cusp Prod construction uses the is Cusp Prod Char of squarefree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquarefreeLabelIsCuspidalParabolicProductCharact.lean#L65-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquarefreeLabelIsCuspidalParabolicProductCharact.lean#L65-L84

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_ee.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HarishChandraLabels_Basics
import Definitions.hex_d0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrrRepHarishChandraDistinctCuspidalLabelsStatement
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionCuspidalParabolicProductStatement
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonotoneBlocksSameHarishChandraCharacterStatement
import Definitions.hex_32.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeLabelIsCuspidalParabolicProductCharact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES
noncomputable section
open GlobalTheory GlobalTheory.SqfreeCuspProd

theorem GlobalTheory.SqfreeCuspProd.isCuspProdChar_of_squarefree : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (C : LabelConv K)
    (O : LabelMap K C) (r : ℕ) (τ : FDRep ℂ (GL (Fin r) K)) (f : K[X]), Simple τ → HasLabelO O τ f →
    Squarefree f → GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.IsCuspProdChar (fun x : GL (Fin r) K => τ.character x) := by sorry
