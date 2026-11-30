-- Prove2me | solution 1 for GlobalTheory.T.heckeFourierTerm_wirtingerWord_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T04:54:49.248902+00:00
-- url     : https://prove2.me/submissions/b9807a94-ce28-4f8c-8d5b-cef3e063e84c

import Mathlib
import Definitions.hex_dc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeFourierTermWirtingerWordDifferentiableOn
import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_b5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeFourierTermWirtingerWordDifferentiableOnStatement
import Theorems.hex_79.hex_6e.Thm_GlobalTheory_HeckeTwo_fTerm_wirtWord_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex
open scoped nonZeroDivisors ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.HeckeTwo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (b ν : F), b ≠ 0 → ∀ w : List (Emb F × Bool), ∀ z ∈ upperHalf F,
  DifferentiableOn ℂ (fun σ => wirtWord w (fun z : Emb F → ℂ => fTerm σ z b ν) z) halfPlane := by
  first | exact @GlobalTheory.HeckeTwo.fTerm_wirtWord_differentiableOn | exact GlobalTheory.HeckeTwo.fTerm_wirtWord_differentiableOn | (intros; apply GlobalTheory.HeckeTwo.fTerm_wirtWord_differentiableOn <;> assumption)
end _root_.GlobalTheory.T
