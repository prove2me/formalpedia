-- Prove2me | solution 1 for GlobalTheory.T.exists_additive_frobeniusPullback_cotangent_mod_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:40:04.571846+00:00
-- url     : https://prove2.me/submissions/cbcbfd79-51b8-4151-8c37-1e03f3fd05c6

import Mathlib
import Definitions.hex_b6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFrobeniusPullbackCotangentModVersc
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_f4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFrobeniusPullbackCotangentModVerscStatement
import Theorems.hex_37.hex_9e.Thm_GlobalTheory_PDivGroup_exists_cobOne_relFrob_eq_zero_dUnit_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K), ∀ w : Cot K ((frobTwist h G).A 1), ∃ (β : (frobTwist h G).A 1) (w' : Cot K (G.A 1)), cobOne K (G.A 1) ((relFrob h G).app 1 β) = 0 ∧ dUnit K β = w + cotMap ((verschiebung h G).app 1) w' := by
  first | exact @GlobalTheory.PDivGroup.exists_cobOne_relFrob_eq_zero_dUnit_eq | exact GlobalTheory.PDivGroup.exists_cobOne_relFrob_eq_zero_dUnit_eq | (intros; apply GlobalTheory.PDivGroup.exists_cobOne_relFrob_eq_zero_dUnit_eq <;> assumption)
end _root_.GlobalTheory.T
