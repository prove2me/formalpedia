-- Prove2me | Theorems.hex_33.hex_8f.Thm_GlobalTheory_OddFrame_IsMF_mono
-- name    : GlobalTheory.OddFrame.IsMF.mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:36:25.077647+00:00
-- url     : https://prove2.me/theorems/338f6e39-6e73-438b-80e9-c6a0026648aa
-- title:
--   Is MF: mono
-- statement:
--   The Is MF construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L69-L70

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

theorem GlobalTheory.OddFrame.IsMF.mono {Γ Γ' : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (h : IsMF Γ k f) (hle : Γ' ≤ Γ) :
    IsMF Γ' k f := by sorry
