-- Prove2me | solution 1 for GlobalTheory.ThK.SplitInv.TrivQuot.rStable_span_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:13.078294+00:00
-- url     : https://prove2.me/submissions/7d25d74f-dbae-4662-a333-352842f81949

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
import Theorems.hex_83.hex_74.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rtL_apply
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d2.hex_68.Thm_GlobalTheory_CuspRep_RankOne_rt_rt
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_dc.hex_dc.Thm_GlobalTheory_ThK_SplitInv_rt_rt
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]
namespace GlobalTheory.ThK.SplitInv.TrivQuot
theorem _root_.solution (G₀ : Subgroup H) (a : H → ℂ) :
    RStable G₀ (Submodule.span ℂ {ψ | ∃ g ∈ G₀, ψ = rt g a}) := by
  intro φ hφ k hk
  rw [← rtL_apply]
  refine (Submodule.span_le (p := (Submodule.span ℂ {ψ | ∃ g ∈ G₀, ψ = rt g a}).comap (rtL k))).2 ?_ hφ
  rintro _ ⟨g, hg, rfl⟩
  exact Submodule.subset_span ⟨k * g, G₀.mul_mem hk hg, by rw [rtL_apply, rt_rt]⟩
end GlobalTheory.ThK.SplitInv.TrivQuot
