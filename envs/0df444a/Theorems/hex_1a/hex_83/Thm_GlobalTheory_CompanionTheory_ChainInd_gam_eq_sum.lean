-- Prove2me | Theorems.hex_1a.hex_83.Thm_GlobalTheory_CompanionTheory_ChainInd_gam_eq_sum
-- name    : GlobalTheory.CompanionTheory.ChainInd.gam_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:52:34.27504+00:00
-- url     : https://prove2.me/theorems/1a83ecfa-9090-558d-9024-7b7ff5be8bd7
-- title:
--   Chain Ind: gam eq sum
-- statement:
--   The Chain Ind construction uses the gam eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L211-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L211-L224

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {m : ℕ}
open Classical

theorem GlobalTheory.CompanionTheory.ChainInd.gam_eq_sum (y : (Fin m → SignType) → ℝ) (a : Fin m → ℝ) (h0 : ¬ y 0 < sdot 0 a) :
    gam y a = ∑ s ∈ (Finset.univ : Finset (Finset (Fin m → SignType))).filter
      (fun s : Finset (Fin m → SignType) =>
        IsChain SLe (↑s : Set (Fin m → SignType)) ∧ ∀ e ∈ s, y e < sdot e a), (-1 : ℝ) ^ s.card := by sorry
