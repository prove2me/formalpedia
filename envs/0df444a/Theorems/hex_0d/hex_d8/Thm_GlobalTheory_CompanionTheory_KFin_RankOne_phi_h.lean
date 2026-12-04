-- Prove2me | Theorems.hex_0d.hex_d8.Thm_GlobalTheory_CompanionTheory_KFin_RankOne_phi_h
-- name    : GlobalTheory.CompanionTheory.KFin.RankOne.phi_h
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:33:11.989064+00:00
-- url     : https://prove2.me/theorems/0dd8ba7d-8045-5a75-86d8-af714bd58a93
-- title:
--   Rank One: phi h
-- statement:
--   The Rank One construction uses the phi h property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeRankOneSplit.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeRankOneSplit.lean#L19-L23

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_fe.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeRankOneSplit
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.RankOne
variable {k R V : Type} [Field k] [CommRing R] [AddCommGroup V] [Module R V]

theorem GlobalTheory.CompanionTheory.KFin.RankOne.phi_h {c : R →+* R} {h : V → V → R} (hh : IsHerm c h) (φ : R ≃+* k × k)
    (hc : ∀ r, φ (c r) = (φ r).swap) (r r' : R) (w : V) (δ : k) (hd : φ (h w w) = (δ, δ)) :
    φ (h (r • w) (r' • w)) = ((φ r').1 * (φ r).2 * δ, (φ r').2 * (φ r).1 * δ) := by sorry
