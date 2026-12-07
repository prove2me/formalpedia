-- Prove2me | Theorems.hex_02.hex_08.Thm_GlobalTheory_HoweLocal_Fld_isField_of_isEmpty
-- name    : GlobalTheory.HoweLocal.Fld.isField_of_isEmpty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:41:41.495179+00:00
-- url     : https://prove2.me/theorems/02083ece-442b-560a-ac49-0c260d4c6558
-- title:
--   Fld: is Field of is Empty
-- statement:
--   The Fld construction uses the is Field of is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldTensorOfIsEmptyAlgHom.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldTensorOfIsEmptyAlgHom.lean#L50-L53

import Mathlib
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldTensorOfIsEmptyAlgHom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.Fld
open Polynomial
open scoped IntermediateField

theorem GlobalTheory.HoweLocal.Fld.isField_of_isEmpty : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) → IsField (Fv F v ⊗[F] E) := by sorry
