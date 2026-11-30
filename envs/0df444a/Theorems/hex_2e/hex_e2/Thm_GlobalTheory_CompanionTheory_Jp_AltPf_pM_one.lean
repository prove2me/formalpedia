-- Prove2me | Theorems.hex_2e.hex_e2.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_pM_one
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.pM_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:29.842231+00:00
-- url     : https://prove2.me/theorems/2ee21d76-e5b0-57b5-96fe-adcfb65e26b3
-- title:
--   Alt Pf: p M one
-- statement:
--   The Alt Pf construction uses the p M one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L23-L25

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
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Jp.AltPf.pM_one : pM (1 : GL (Fin n) R) 1 0 = 1 := by sorry
