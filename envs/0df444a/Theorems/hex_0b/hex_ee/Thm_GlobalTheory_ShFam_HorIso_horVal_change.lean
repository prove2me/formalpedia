-- Prove2me | Theorems.hex_0b.hex_ee.Thm_GlobalTheory_ShFam_HorIso_horVal_change
-- name    : GlobalTheory.ShFam.HorIso.horVal_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:30:14.451628+00:00
-- url     : https://prove2.me/theorems/0bee4c4f-71c8-52db-873f-0d4e2613c9f7
-- title:
--   Hor Iso: hor Val change
-- statement:
--   The Hor Iso construction uses the hor Val change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalCoordinateLatticeIsometryDetOne.lean#L86-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalCoordinateLatticeIsometryDetOne.lean#L86-L111

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HorIso

theorem GlobalTheory.ShFam.HorIso.horVal_change {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {G B B' : Matrix (m ⊕ n) (m ⊕ n) ℂ} {C : Matrix n (m ⊕ n) ℂ} {C' : Matrix m (m ⊕ n) ℂ} (hG : G.det ≠ 0)
    (hB : Bᵀ * G * B' = G) (h0 : C * ((Gᵀ)⁻¹ * C'ᵀ) = 0) (hR : ∃ R : Matrix m (m ⊕ n) ℂ, R * ((Gᵀ)⁻¹ * C'ᵀ) = 1)
    (hS : ∃ S : Matrix (m ⊕ n) n ℂ, C * S = 1) :
    (C * B * ((Gᵀ)⁻¹ * (C' * B')ᵀ) = 0 ∧ (∃ R : Matrix m (m ⊕ n) ℂ, R * ((Gᵀ)⁻¹ * (C' * B')ᵀ) = 1) ∧
      ∃ S : Matrix (m ⊕ n) n ℂ, C * B * S = 1) ∧
    horVal ((Gᵀ)⁻¹ * (C' * B')ᵀ) (C * B) = horVal ((Gᵀ)⁻¹ * C'ᵀ) C * B.det := by sorry
