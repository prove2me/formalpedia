-- Prove2me | solution 1 for GlobalTheory.T.goodTupleProjector_isProj_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:23:51.441574+00:00
-- url     : https://prove2.me/submissions/95d762c5-9e0d-40f8-b74e-52f93d4b3c56

import Mathlib
import Definitions.hex_c7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentral
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_67.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentralStatement
import Theorems.hex_eb.hex_a1.Thm_GlobalTheory_BadShare_eGood_isProj_central


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (m : ℕ) (ι : Type) [Fintype ι] (τ : ι → (ZMod g)[X] → GG g N → ℂ) (ch : ι → Fin m → (ZMod g)ˣ), (∀ v, IsSeries (τ v)) → IsProj (eGood τ ch) ∧ ∀ a, conv (eGood τ ch) a = conv a (eGood τ ch) := by
  first | exact @GlobalTheory.BadShare.eGood_isProj_central | exact GlobalTheory.BadShare.eGood_isProj_central | (intros; apply GlobalTheory.BadShare.eGood_isProj_central <;> assumption)
end _root_.GlobalTheory.T
