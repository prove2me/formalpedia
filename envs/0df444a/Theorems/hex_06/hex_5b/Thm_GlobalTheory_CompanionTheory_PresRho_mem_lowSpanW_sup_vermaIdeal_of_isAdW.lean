-- Prove2me | Theorems.hex_06.hex_5b.Thm_GlobalTheory_CompanionTheory_PresRho_mem_lowSpanW_sup_vermaIdeal_of_isAdW
-- name    : GlobalTheory.CompanionTheory.PresRho.mem_lowSpanW_sup_vermaIdeal_of_isAdW
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:06:17.274559+00:00
-- url     : https://prove2.me/theorems/065b63d7-deef-5a46-aa54-f0b12d8740d9
-- title:
--   Pres Rho: mem low Span W sup verma Ideal of is Ad W
-- statement:
--   The Pres Rho construction uses the mem low Span W sup verma Ideal of is Ad W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVerma.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVerma.lean#L88-L92

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVerma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.mem_lowSpanW_sup_vermaIdeal_of_isAdW {n : ℕ} (μ : Fin n → ℤ) (x : U n) (hx : IsAdW μ x) :
    x ∈ lowSpanW μ ⊔ vermaIdeal (rhoVec n) := by sorry
