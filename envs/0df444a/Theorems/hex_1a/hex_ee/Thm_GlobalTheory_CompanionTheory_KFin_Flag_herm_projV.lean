-- Prove2me | Theorems.hex_1a.hex_ee.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_projV
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.herm_projV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:27:48.223188+00:00
-- url     : https://prove2.me/theorems/1aee9071-3486-5e87-89f9-3de1b23037a6
-- title:
--   Flag: herm proj V
-- statement:
--   The Flag construction uses the herm proj V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L105-L108

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.Flag.herm_projV (H : IsHerm c h) {x y : V} (hy : IsHyp h x y) (z w : V) :
    h (projV H x y z) (projV H x y w) = h z w - c (h y z) * h x w - c (h x z) * h y w := by sorry
