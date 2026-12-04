-- Prove2me | Theorems.hex_24.hex_e1.Thm_GlobalTheory_InertBigCell_KAtD_inv
-- name    : GlobalTheory.InertBigCell.KAtD_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:49:13.605721+00:00
-- url     : https://prove2.me/theorems/24e1a332-96df-5f47-af96-b7d2a8d34a0d
-- title:
--   Inert Big Cell: KAt D inv
-- statement:
--   The Inert Big Cell construction uses the KAt D inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean#L131-L135

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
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
open GlobalTheory GlobalTheory.InertBigCell
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F}
open GlobalTheory.InertDbl

theorem GlobalTheory.InertBigCell.KAtD_inv {g : UD σ W} (hg : g ∈ KAtD σ W v) : g⁻¹ ∈ KAtD σ W v := by sorry
