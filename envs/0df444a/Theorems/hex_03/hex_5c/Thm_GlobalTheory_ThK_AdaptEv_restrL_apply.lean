-- Prove2me | Theorems.hex_03.hex_5c.Thm_GlobalTheory_ThK_AdaptEv_restrL_apply
-- name    : GlobalTheory.ThK.AdaptEv.restrL_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:08:09.070525+00:00
-- url     : https://prove2.me/theorems/035c9049-5d63-52f6-88c1-feafc0f04e0a
-- title:
--   Adapt Ev: restr L apply
-- statement:
--   The Adapt Ev construction uses the restr L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixExtendByZeroAdd.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixExtendByZeroAdd.lean#L19-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem GlobalTheory.ThK.AdaptEv.restrL_apply {κ ι κ₁ R : Type} [Zero R] (eq : κ ≃ ι ⊕ κ₁) (Φ : (κ → R) → ℂ) (y : κ₁ → R) :
    restrL eq Φ y = Φ (ext0 eq y) := by sorry
