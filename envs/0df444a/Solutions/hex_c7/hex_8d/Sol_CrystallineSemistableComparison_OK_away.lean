-- Prove2me | solution 1 for CrystallineSemistableComparison.OK_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:15.421696+00:00
-- url     : https://prove2.me/submissions/7679e056-4ac1-4295-bcff-885fe01e9e1c

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Theorems.hex_6d.hex_ae.Thm_CrystallineSemistableComparison_norm_lt_one_of_irreducible
import Theorems.hex_79.hex_4b.Thm_CrystallineSemistableComparison_ne_zero_of_irreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
theorem _root_.solution {ϖ : OK l K} (h : Irreducible ϖ) : IsLocalization.Away ϖ K := by
  have h0 := ne_zero_of_irreducible h
  have h1 := norm_lt_one_of_irreducible h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine IsUnit.mk0 _ ?_
    show ((ϖ ^ n : OK l K) : K) ≠ 0
    intro e
    apply h0
    have : ((ϖ : K) : PadicAlgCl l) ^ n = 0 := by
      have := congrArg (fun z : K => (z : PadicAlgCl l)) e
      simpa using this
    exact pow_eq_zero_iff'.1 this |>.1
  · intro z
    by_cases hz : z = 0
    · exact ⟨⟨0, 1⟩, by simp [hz]⟩
    have hz' : 0 < ‖(z : PadicAlgCl l)‖ := norm_pos_iff.2 (by exact_mod_cast hz)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hz') h1
    refine ⟨⟨⟨z * (ϖ : K) ^ n, (mem_OK _).2 ?_⟩, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    · show ‖((z * (ϖ : K) ^ n : K) : PadicAlgCl l)‖ ≤ 1
      rw [IntermediateField.coe_mul, IntermediateField.coe_pow, norm_mul, norm_pow]
      have := mul_lt_mul_of_pos_left hn hz'
      rw [mul_inv_cancel₀ hz'.ne'] at this
      exact this.le
    · rfl
  · intro x y e
    exact ⟨1, by simpa using Subtype.ext e⟩
end CrystallineSemistableComparison
