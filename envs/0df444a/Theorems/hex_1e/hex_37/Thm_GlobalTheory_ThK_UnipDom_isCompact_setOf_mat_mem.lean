-- Prove2me | Theorems.hex_1e.hex_37.Thm_GlobalTheory_ThK_UnipDom_isCompact_setOf_mat_mem
-- name    : GlobalTheory.ThK.UnipDom.isCompact_setOf_mat_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:09:12.673626+00:00
-- url     : https://prove2.me/theorems/1e37c5b5-bb39-54fe-a072-e80e80bbf9f5
-- title:
--   Unip Dom: is Compact set Of mat mem
-- statement:
--   The Unip Dom construction uses the is Compact set Of mat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCompactPreimage.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCompactPreimage.lean#L9-L32

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_a7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom

theorem GlobalTheory.ThK.UnipDom.isCompact_setOf_mat_mem (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (C : Set (Matrix (Fin n) (Fin n) (AE F E))) (hC : IsCompact C) :
    IsCompact {g : UA σ J | mat g ∈ C ∧ mat g⁻¹ ∈ C} := by sorry
