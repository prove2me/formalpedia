-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.f_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:09.41756+00:00
-- url     : https://prove2.me/submissions/7212b073-87ed-4e2c-8a60-03086c519aaf

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
import Theorems.hex_78.hex_1c.Thm_GlobalTheory_CompanionTheory_HalfWeight_per_emod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution (f : ℤ → ℂ) (d : ℕ) [NeZero d] (hf : ∀ x, f (x + d) = f x) (x : ℤ) :
    f (((x : ZMod d).val : ℕ) : ℤ) = f x := by
  rw [ZMod.val_intCast]
  exact per_emod f d hf x
end GlobalTheory.CompanionTheory.HalfWeight
