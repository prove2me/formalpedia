-- Prove2me | Theorems.hex_3d.hex_f8.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_norm_entry_le
-- name    : GlobalTheory.CompanionTheory.DInt2.Drho.norm_entry_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:59.089743+00:00
-- url     : https://prove2.me/theorems/3df8bdd6-29b9-59d0-bad4-eb7024acccd6
-- title:
--   Drho: norm entry le
-- statement:
--   The Drho construction uses the norm entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L36-L41

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.Drho

theorem GlobalTheory.CompanionTheory.DInt2.Drho.norm_entry_le (a : Fin 2) (h : M22) : ‖((h a 0 : ℝ) : ℂ)‖ ≤ ‖al h‖ := by sorry
