-- Prove2me | Theorems.hex_1f.hex_4c.Thm_GlobalTheory_DblVacFlip_flipM_diagCols
-- name    : GlobalTheory.DblVacFlip.flipM_diagCols
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:43:39.217699+00:00
-- url     : https://prove2.me/theorems/1f4c5238-41cc-51cb-b39d-8b0a838dd5fa
-- title:
--   Dbl Vac Flip: flip M diag Cols
-- statement:
--   The Dbl Vac Flip construction uses the flip M diag Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagOneNegOneConjAntidiagonalStabilizerMem.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagOneNegOneConjAntidiagonalStabilizerMem.lean#L54-L56

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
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
open GlobalTheory GlobalTheory.DblVacFlip
open GlobalTheory.DblVac
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

theorem GlobalTheory.DblVacFlip.flipM_diagCols (d : ℕ) : flipM (F := F) (E := E) d ⬝ₘ diagCols (Fin d) = antiCols d := by sorry
