-- Prove2me | Theorems.hex_34.hex_f3.Thm_GlobalTheory_SplitFlip_IsUnif_residue_eq_iff
-- name    : GlobalTheory.SplitFlip.IsUnif.residue_eq_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:21:58.917124+00:00
-- url     : https://prove2.me/theorems/34f3dc8f-6cff-548b-8c2e-89eb272bc86a
-- title:
--   Is Unif: residue eq iff
-- statement:
--   The Is Unif construction uses the residue eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L26-L31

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

theorem GlobalTheory.SplitFlip.IsUnif.residue_eq_iff {ϖ : kˣ} (hϖ : IsUnif ϖ) (x y : 𝒪[k]) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ (ϖ : k)⁻¹ * ((x : k) - y) ∈ 𝒪[k] := by sorry
