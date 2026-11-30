-- Prove2me | Theorems.hex_44.hex_58.Thm_GlobalTheory_SplitFlip_IsUnif_inv_mul_inv_mem
-- name    : GlobalTheory.SplitFlip.IsUnif.inv_mul_inv_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:15.083134+00:00
-- url     : https://prove2.me/theorems/44586b33-c275-5a8d-9e02-f56f0c6b25b4
-- title:
--   Is Unif: inv mul inv mem
-- statement:
--   The Is Unif construction uses the inv mul inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L19-L24

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}

theorem GlobalTheory.SplitFlip.IsUnif.inv_mul_inv_mem {ϖ : kˣ} (hϖ : IsUnif ϖ) {x : k} (hx : x ∉ 𝒪[k]) : (ϖ : k)⁻¹ * x⁻¹ ∈ 𝒪[k] := by sorry
