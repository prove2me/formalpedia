-- Prove2me | Theorems.hex_47.hex_0c.Thm_GlobalTheory_CompanionTheory_KFin_Flag_smem
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.smem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:27:29.75962+00:00
-- url     : https://prove2.me/theorems/470c9f77-073e-591e-90d5-82d1492e70f5
-- title:
--   Flag: smem
-- statement:
--   The Flag construction uses the smem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L120-L121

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

theorem GlobalTheory.CompanionTheory.KFin.Flag.smem {L : Submodule 𝔬 V} {a : R} {z : V} (ha : a ∈ 𝔬) (hz : z ∈ L) : a • z ∈ L := by sorry
