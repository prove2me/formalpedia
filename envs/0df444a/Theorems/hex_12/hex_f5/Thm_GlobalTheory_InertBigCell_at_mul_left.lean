-- Prove2me | Theorems.hex_12.hex_f5.Thm_GlobalTheory_InertBigCell_at_mul_left
-- name    : GlobalTheory.InertBigCell.at_mul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:48:36.763408+00:00
-- url     : https://prove2.me/theorems/12f54d46-e2a1-57e6-a7a0-808c7d436660
-- title:
--   Inert Big Cell: at mul left
-- statement:
--   The Inert Big Cell construction uses the at mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean#L98-L99

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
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
open GlobalTheory GlobalTheory.InertBigCell
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] {v : Pl F}

theorem GlobalTheory.InertBigCell.at_mul_left {X : Matrix n n (AE F E)} (hX : At (evFin F v) X) (Q : Matrix n n (AE F E)) :
    At (evFin F v) (Q * X) := by sorry
