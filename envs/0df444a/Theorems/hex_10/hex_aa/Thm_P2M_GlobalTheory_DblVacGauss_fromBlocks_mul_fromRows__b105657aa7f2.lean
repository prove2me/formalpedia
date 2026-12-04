-- Prove2me | Theorems.hex_10.hex_aa.Thm_P2M_GlobalTheory_DblVacGauss_fromBlocks_mul_fromRows__b105657aa7f2
-- name    : P2M_GlobalTheory_DblVacGauss_fromBlocks_mul_fromRows__b105657aa7f2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:17:41.916787+00:00
-- url     : https://prove2.me/theorems/10aad901-a981-56fd-90d7-a68016ef0ad6
-- title:
--   P2 M Global Theory Dbl Vac Gauss from Blocks mul from Rows  b105657aa7f2: P2 M Global Theory Dbl Vac Gauss from Blocks mul from Rows  b105657aa7f2
-- statement:
--   The P2 M Global Theory Dbl Vac Gauss from Blocks mul from Rows  b105657aa7f2 construction uses the P2 M Global Theory Dbl Vac Gauss from Blocks mul from Rows  b105657aa7f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumStabilizerGaussDecompositionBigCell.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumStabilizerGaussDecompositionBigCell.lean#L99-L101

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacGauss
open GlobalTheory.DblVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem P2M_GlobalTheory_DblVacGauss_fromBlocks_mul_fromRows__b105657aa7f2 {d : ℕ} (A B C D X Y : Matrix (Fin d) (Fin d) (AE F E)) :
    Matrix.fromBlocks A B C D * Matrix.fromRows X Y = Matrix.fromRows (A * X + B * Y) (C * X + D * Y) := by sorry

alias «GlobalTheory».«DblVacGauss».«fromBlocks_mul_fromRows'» := P2M_GlobalTheory_DblVacGauss_fromBlocks_mul_fromRows__b105657aa7f2
