-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.highest_weight_successive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:38.097052+00:00
-- url     : https://prove2.me/submissions/de60023c-e7e8-466b-94d2-f263a86d809d

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution : StepHW := by
  intro K N q _ _ _ T ε hmul hone hcomm z μ hz hw
  classical
  have hex : ∃ b, ε b b z ≠ 0 := by
    by_contra h
    push_neg at h
    apply hz
    calc z = (∑ a, ε a a) z := by rw [hone]; rfl
      _ = ∑ a, ε a a z := LinearMap.sum_apply _ _ _
      _ = 0 := Finset.sum_eq_zero fun a _ => h a
  obtain ⟨b0, hb0⟩ := hex
  obtain ⟨b, hbS, hmax⟩ := (Finset.univ.filter (fun a => ε a a z ≠ 0)).exists_max_image id
    ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩⟩
  have hbz : ε b b z ≠ 0 := (Finset.mem_filter.mp hbS).2
  have hzero : ∀ c, b < c → ε c c z = 0 := fun c hc => by
    by_contra h
    have := hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact absurd hc (not_lt.mpr this)
  have hprod : ∀ a c d e (w : N), ε a c (ε d e w) = if c = d then ε a e w else 0 := by
    intro a c d e w
    rw [← Module.End.mul_apply, hmul]
    split_ifs <;> rfl
  refine ⟨b, hbz, ?_, ?_⟩
  · intro a c hac
    have h1 : T a c z = -(ε a c z) := by
      have := hw.1 a c hac
      rw [LinearMap.add_apply] at this
      exact eq_neg_of_add_eq_zero_left this
    have hcm : T a c (ε b b z) = ε b b (T a c z) := LinearMap.congr_fun (hcomm a c b b).eq z
    rw [hcm, h1, map_neg, hprod]
    split_ifs with hba
    · subst hba
      have h3 : ε b c z = ε b c (ε c c z) := by rw [hprod, if_pos rfl]
      rw [h3, hzero c hac, map_zero, neg_zero]
    · rw [neg_zero]
  · intro a
    have h1 : T a a z = μ a • z - ε a a z := by
      have := hw.2 a
      rw [LinearMap.add_apply] at this
      exact eq_sub_of_add_eq this
    have hcm : T a a (ε b b z) = ε b b (T a a z) := LinearMap.congr_fun (hcomm a a b b).eq z
    rw [hcm, h1, map_sub, map_smul, hprod]
    by_cases hab : a = b
    · subst hab
      simp [sub_smul]
    · rw [if_neg (Ne.symm hab)]
      simp [Pi.single_apply, hab]
end Formalism.CohomologicalDescent.LP
