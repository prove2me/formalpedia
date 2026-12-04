-- Prove2me | Theorems.hex_12.hex_0b.Thm_GlobalTheory_Mem_HostFrames_hostHyp_of_gaps
-- name    : GlobalTheory.Mem.HostFrames.hostHyp_of_gaps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:49:24.948539+00:00
-- url     : https://prove2.me/theorems/120bd513-fdc8-54e5-959d-9d33c63a43d9
-- title:
--   Host Frames: host Hyp of gaps
-- statement:
--   The Host Frames construction uses the host Hyp of gaps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StandardLatticesDiagonal.lean#L135-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StandardLatticesDiagonal.lean#L135-L231

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mem.HostFrames.hostHyp_of_gaps (D : D7) (h Δ : ℕ)
    (hh : 256 * ((D.R.N D.R.m : ℕ) : ℝ) ^ 4 ≤ h) (hΔ : 256 * ((D.R.N D.R.m : ℕ) : ℝ) ^ 4 ≤ Δ)
    (hg : ∀ u τ, (∀ j, (D.hcW u τ).e j - (D.hcW u τ).b j = h) ∧
      (∀ (j : Fin D.R.m) (hj : j.1 + 1 < D.R.m), (D.hcW u τ).b ⟨j.1 + 1, hj⟩ - (D.hcW u τ).e j = h) ∧
      ∀ i : Fin (D.R.k - 1), (D.hcW u τ).v i = ((D.R.k - 2 - i.1 : ℕ) : ℚ) * (4 * Δ))
    (hb : ∀ u τ (hm : 0 < D.R.m), 100 * (D.R.r : ℝ) ^ 4 ≤ (((D.hcW u τ).b ⟨0, hm⟩ : ℚ) : ℝ)) : HostHyp D := by sorry
