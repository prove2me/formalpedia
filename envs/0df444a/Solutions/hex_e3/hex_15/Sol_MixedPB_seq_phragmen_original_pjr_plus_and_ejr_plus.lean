-- Prove2me | solution 1 for MixedPB.seq_phragmen_original_pjr_plus_and_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:25:46.930123+00:00
-- url     : https://prove2.me/submissions/7cb759eb-0a55-4c93-b137-eab3f1f3f651

import Theorems.hex_a6.hex_ef.Thm_MixedPB_seq_phragmen_pjr_plus_up_to_any_project
import Theorems.hex_c0.hex_9a.Thm_MixedPB_seq_phragmen_ejr_plus_for_small_groups
import Theorems.hex_7e.hex_98.Thm_MixedPB_seq_phragmen_adapted_eq_original_without_preselection
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓf : Fin n → ℝ) (Q : Finset P)
    (hQ : SeqPhragmenOrigRun I I.budget (fun _ => 0) ∅ ℓf Q) :
    (∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p) ∧
    EJRPlus I (1 / (n : ℝ)) Q := by
  have hrun : IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q :=
    ⟨ℓf, (seq_phragmen_adapted_eq_original_without_preselection I I.budget ℓf Q).mpr hQ⟩
  exact ⟨seq_phragmen_pjr_plus_up_to_any_project I Q hrun,
    (seq_phragmen_ejr_plus_for_small_groups I Q hrun 0).2⟩
