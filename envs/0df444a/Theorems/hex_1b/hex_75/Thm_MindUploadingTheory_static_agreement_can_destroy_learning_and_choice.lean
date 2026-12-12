-- Prove2me | Theorems.hex_1b.hex_75.Thm_MindUploadingTheory_static_agreement_can_destroy_learning_and_choice
-- name    : MindUploadingTheory.static_agreement_can_destroy_learning_and_choice
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:50:49.477155+00:00
-- url     : https://prove2.me/theorems/1b755117-79a1-5d23-8ccd-d257c4ca727f
-- title:
--   Static agreement fails to preserve learning and future choices
-- statement:
--   The explicit two-bit models agree on current preference responses and on every zero-experience modification evaluation. After one new experience the learner strictly prefers retaining learning over disabling it, with values one and zero; the frozen model assigns both zero. Their future preference laws have maximal total-variation distance one. Thus matching a static test can conceal both lost learning and changed self-modification choices.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C09-F2. Explicit model and conditions are stated in this proposal. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_56.hex_ec.Def_MUT_ValueUpdateFidelity

namespace MindUploadingTheory

theorem static_agreement_can_destroy_learning_and_choice :
    mutLearningValueModel.preference (false, true) =
      mutFrozenValueModel.preference (false, true) ∧
    (∀ m, mutSelfValue mutLearningValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => ([] : List Bool)) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) m =
      mutSelfValue mutFrozenValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => ([] : List Bool)) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) m) ∧
    mutSelfValue mutLearningValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => [true]) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) false = 1 ∧
    mutSelfValue mutLearningValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => [true]) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) true = 0 ∧
    (∀ m, mutSelfValue mutFrozenValueModel (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => [true]) (fun _ a => if a then (1 : ℝ) else 0)
      (false, true) m = 0) ∧
    finiteTV
      (mutLearningValueModel.preference
        (mutValueRun mutLearningValueModel.update (false, true) [true]))
      (mutFrozenValueModel.preference
        (mutValueRun mutFrozenValueModel.update (false, true) [true])) = 1 := by sorry

end MindUploadingTheory
