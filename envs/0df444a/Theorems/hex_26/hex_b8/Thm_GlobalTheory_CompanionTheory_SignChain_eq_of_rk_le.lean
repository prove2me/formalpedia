-- Prove2me | Theorems.hex_26.hex_b8.Thm_GlobalTheory_CompanionTheory_SignChain_eq_of_rk_le
-- name    : GlobalTheory.CompanionTheory.SignChain.eq_of_rk_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:25.39924+00:00
-- url     : https://prove2.me/theorems/26b8a776-a390-52eb-8008-b693ef38c86c
-- title:
--   Sign Chain: eq of rk le
-- statement:
--   The Sign Chain construction uses the eq of rk le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L55-L66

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

theorem GlobalTheory.CompanionTheory.SignChain.eq_of_rk_le {x y : Fin m → SignType} (h : SLe x y) (h' : rk y ≤ rk x) : x = y := by sorry
