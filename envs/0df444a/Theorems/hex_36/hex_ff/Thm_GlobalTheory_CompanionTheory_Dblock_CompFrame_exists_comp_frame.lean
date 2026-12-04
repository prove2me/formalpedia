-- Prove2me | Theorems.hex_36.hex_ff.Thm_GlobalTheory_CompanionTheory_Dblock_CompFrame_exists_comp_frame
-- name    : GlobalTheory.CompanionTheory.Dblock.CompFrame.exists_comp_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:10:41.213538+00:00
-- url     : https://prove2.me/theorems/36ffb8dc-e4e1-5434-a9f3-47413962ca92
-- title:
--   Comp Frame: exists comp frame
-- statement:
--   The Comp Frame construction uses the exists comp frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicHyperbolicComplement.lean#L9-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicHyperbolicComplement.lean#L9-L58

import Mathlib
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_c7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ScalarOnComplement
import Definitions.hex_98.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicHyperbolicComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.CompFrame

theorem GlobalTheory.CompanionTheory.Dblock.CompFrame.exists_comp_frame : ∀ {n D : ℕ} (ε : Fin n → Bool) (C : Matrix (Fin n) (Fin D) ℂ),
    Cᴴ * C = 1 → Cᴴ * Formalism.REAL.Jm ε * C = 0 →
    ∃ (m : ℕ) (R : Matrix (Fin n) (Fin m) ℂ) (ε' : Fin m → Bool),
      Rᴴ * R = 1 ∧ Formalism.REAL.Jm ε * R = R * Formalism.REAL.Jm ε' ∧ Cᴴ * R = 0 ∧
      C * Cᴴ + Formalism.REAL.Jm ε * C * Cᴴ * Formalism.REAL.Jm ε + R * Rᴴ = 1 := by sorry
