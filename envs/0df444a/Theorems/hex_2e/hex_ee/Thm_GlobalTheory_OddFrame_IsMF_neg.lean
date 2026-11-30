-- Prove2me | Theorems.hex_2e.hex_ee.Thm_GlobalTheory_OddFrame_IsMF_neg
-- name    : GlobalTheory.OddFrame.IsMF.neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:16.320861+00:00
-- url     : https://prove2.me/theorems/2eeed9b3-0e0b-475e-8962-a38422ed7222
-- title:
--   Is MF: neg
-- statement:
--   The Is MF construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L91-L93

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.IsMF.neg {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (hf : IsMF Γ k f) : IsMF Γ k (-f) := by sorry
