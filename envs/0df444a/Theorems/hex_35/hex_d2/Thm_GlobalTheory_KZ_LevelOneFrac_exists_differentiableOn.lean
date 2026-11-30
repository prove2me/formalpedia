-- Prove2me | Theorems.hex_35.hex_d2.Thm_GlobalTheory_KZ_LevelOneFrac_exists_differentiableOn
-- name    : GlobalTheory.KZ.LevelOneFrac.exists_differentiableOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:23:52.977278+00:00
-- url     : https://prove2.me/theorems/35d264c7-d07d-5792-b51b-03ef17856389
-- title:
--   Level One Frac: exists differentiable On
-- statement:
--   The Level One Frac construction uses the exists differentiable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerMemAdjoinJOfSlTwoIntInvariant.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerMemAdjoinJOfSlTwoIntInvariant.lean#L64-L75

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial

theorem GlobalTheory.KZ.LevelOneFrac.exists_differentiableOn {h : ℂ → ℂ} (hm : MeromorphicOn h Hs) (n : ℕ) (c : ℕ → ℂ → ℂ)
    (hc : ∀ i, DifferentiableOn ℂ (c i) Hs)
    (hrel : ∀ᶠ w in codiscreteWithin Hs, h w ^ n + ∑ i ∈ Finset.range n, c i w * h w ^ i = 0) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ h =ᶠ[codiscreteWithin Hs] φ := by sorry
