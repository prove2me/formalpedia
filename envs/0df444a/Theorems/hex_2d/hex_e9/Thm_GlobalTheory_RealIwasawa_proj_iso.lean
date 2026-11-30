-- Prove2me | Theorems.hex_2d.hex_e9.Thm_GlobalTheory_RealIwasawa_proj_iso
-- name    : GlobalTheory.RealIwasawa.proj_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:51:26.068354+00:00
-- url     : https://prove2.me/theorems/2de9c0e0-2cf8-5019-9244-bb3d8118b0f0
-- title:
--   Real Iwasawa: proj iso
-- statement:
--   The Real Iwasawa construction uses the proj iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L380-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L380-L384

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}
variable {ε : Fin n → Bool}
variable {a : ℕ} {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.RealIwasawa.proj_iso (hW : IsIsoFlag ε j W) {T : Matrix (Fin n) (Fin n) ℂ} (h0 : Tᴴ = T)
    (h1 : ∀ y, T *ᵥ y ∈ W (Fin.last a)) : T * Formalism.REAL.Jm ε * T = 0 := by sorry
