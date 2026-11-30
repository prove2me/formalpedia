-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.inFlagDomain_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:01:12.910829+00:00
-- url     : https://prove2.me/submissions/d59f7a6b-6131-403f-930f-a4d3efb8e61a

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Theorems.hex_06.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_gram_signature_two_one_entry_zero_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution (z : ℂ) : InFlagDomain 2 1 !![1, 0; z, 1] ↔ ‖z‖ < 1 := by
  have h : -gramHead (sigForm 2 1) (2 - 1) !![1, 0; z, 1]
      = diagonal (fun _ : {a : Fin 2 // (a : ℕ) < 1} => ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    ext a b
    have ha : a = default := Subsingleton.elim (α := {a : Fin 2 // (a : ℕ) < 1}) _ _
    have hb : b = default := Subsingleton.elim (α := {a : Fin 2 // (a : ℕ) < 1}) _ _
    subst ha; rw [hb]
    rw [diagonal_apply_eq, Matrix.neg_apply]
    change -(gramOf (sigForm 2 1) !![1, 0; z, 1] 0 0) = _
    rw [gram_signature_two_one_entry_zero_zero, neg_neg]
  unfold InFlagDomain
  rw [h, posDef_diagonal_iff]
  have hu : IsUnit (!![1, 0; z, 1] : Matrix (Fin 2) (Fin 2) ℂ).det := by simp [det_fin_two_of]
  simp only [hu, true_and, Complex.zero_lt_real, forall_const]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; nlinarith [norm_nonneg z]
end GlobalTheory.CompanionTheory.Ar.PB.Model
