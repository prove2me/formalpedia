-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.rootCount_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:04.378917+00:00
-- url     : https://prove2.me/submissions/de506986-6ec3-43fa-885c-cb866490625b

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount
namespace GlobalTheory.CompanionTheory.SqrtCount
theorem _root_.solution (n : ℤ) (e : ℕ) [NeZero e] :
    rootCount n e = (univ.filter (fun x : ZMod e => x ^ 2 = (n : ZMod e))).card := by
  classical
  rw [rootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
end GlobalTheory.CompanionTheory.SqrtCount
