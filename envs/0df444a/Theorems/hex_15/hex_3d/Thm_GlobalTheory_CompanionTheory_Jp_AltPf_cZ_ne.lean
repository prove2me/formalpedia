-- Prove2me | Theorems.hex_15.hex_3d.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_cZ_ne
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.cZ_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:53:23.869125+00:00
-- url     : https://prove2.me/theorems/153dfadc-20ba-56e0-a37c-548bf39e7627
-- title:
--   Alt Pf: c Z ne
-- statement:
--   The Alt Pf construction uses the c Z ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L293-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L293-L320

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {k : Type} [Field k] [Fintype k]

theorem GlobalTheory.CompanionTheory.Jp.AltPf.cZ_ne (hPos : JpPos) {r t : ℕ} (hrt : r + t = n) (ψ₀ : AddChar k ℂ) (hψ : ψ₀ ≠ 1)
    (β : Matrix (Fin n) (Fin n) k) (hβ : β.rank = r) : cZ ψ₀ β ((t : ℂ) / 2) ≠ 0 := by sorry
