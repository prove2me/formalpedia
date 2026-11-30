-- Prove2me | Theorems.hex_14.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_le_of_finrank
-- name    : GlobalTheory.CompanionTheory.Ar.HT.Lagr.le_of_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:33.493419+00:00
-- url     : https://prove2.me/theorems/14b96404-d599-5cae-bba3-ef608b304ace
-- title:
--   Lagr: le of finrank
-- statement:
--   The Lagr construction uses the le of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L77-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L77-L95

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {O : Type} [CommRing O] [IsDomain O]
variable {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]

theorem GlobalTheory.CompanionTheory.Ar.HT.Lagr.le_of_finrank (B : M →ₗ[O] M →ₗ[O] O) (W N : Submodule O M)
    (hN : ∀ x, x ∈ N ↔ ∀ y ∈ W, B x y = 0) (hNW : N ≤ W)
    (hr : 2 * Module.finrank O W ≤ Module.finrank O M) : W ≤ N := by sorry
