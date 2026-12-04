-- Prove2me | Theorems.hex_0c.hex_7c.Thm_GlobalTheory_CompanionTheory_KFin_Flag_perp_ne_top
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.perp_ne_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:52.874502+00:00
-- url     : https://prove2.me/theorems/0c7ca238-522b-5bd4-b8ec-0026d6e4b2f4
-- title:
--   Flag: perp ne top
-- statement:
--   The Flag construction uses the perp ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L597-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L597-L604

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
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.Flag.perp_ne_top (hR : IsHermRing c 𝔬) (H : IsHerm c h) {x y : V} (hy : IsHyp h x y) :
    perp H x y ≠ ⊤ := by sorry
