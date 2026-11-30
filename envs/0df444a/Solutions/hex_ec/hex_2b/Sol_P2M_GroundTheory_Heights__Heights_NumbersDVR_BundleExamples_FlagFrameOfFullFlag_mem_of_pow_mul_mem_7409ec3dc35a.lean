-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_mem_of_pow_mul_mem_7409ec3dc35a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:44:55.833141+00:00
-- url     : https://prove2.me/submissions/aa336c87-5ec5-47ae-8c47-eff7a791aadb

import Mathlib
import Definitions.hex_1a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisMore
import Definitions.hex_5b.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFrameOfFullFlag
import Theorems.hex_6e.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_ideal_eq_top_68d35c544590

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
theorem _root_.solution {F Ω : Type*} [CommRing F] [Field Ω] [Algebra F Ω] (S : Subalgebra F Ω)
    {k : ℕ} (f c : Fin k → Ω) (hf : ∀ l, f l ∈ S) (hc : ∀ l, c l ∈ S) (hsum : ∑ l, c l * f l = 1)
    (a : Ω) (ha : ∀ l, ∃ n : ℕ, f l ^ n * a ∈ S) : a ∈ S := by
  let J : Ideal S :=
    { carrier := {r | (r : Ω) * a ∈ S}
      add_mem' := fun {r t} hr ht => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] at hr ht ⊢
        exact add_mem hr ht
      zero_mem' := by simp
      smul_mem' := fun r t ht => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at ht ⊢
        exact mul_mem r.2 ht }
  have hJ : J = ⊤ := by
    refine ideal_eq_top (fun l => (⟨f l, hf l⟩ : S)) (fun l => ⟨c l, hc l⟩) ?_ J ?_
    · apply Subtype.ext
      simpa using hsum
    · intro l
      obtain ⟨n, hn⟩ := ha l
      exact ⟨n, by simpa [J] using hn⟩
  have h1 : (1 : S) ∈ J := hJ ▸ Submodule.mem_top
  simpa [J] using h1
end GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
