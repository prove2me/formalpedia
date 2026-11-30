-- Prove2me | Theorems.hex_10.hex_e0.Thm_GlobalTheory_CompanionTheory_SignChain_hi_mem
-- name    : GlobalTheory.CompanionTheory.SignChain.hi_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:16:49.070804+00:00
-- url     : https://prove2.me/theorems/10e007ed-cce0-4c12-9127-ab570d1b5e83
-- title:
--   Sign Chain: hi mem
-- statement:
--   The Sign Chain construction uses the hi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L90-L91

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.SignChain.hi_mem {S : Finset (Fin m → SignType)} (h : S.Nonempty) : hi S ∈ S := by sorry
