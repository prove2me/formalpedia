-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.vogan_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:16:32.595115+00:00
-- url     : https://prove2.me/submissions/493e7aaf-64be-4b23-920f-1451f2343690

import Definitions.hex_5d.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBound
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Theorems.hex_3a.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_gap_at_noncompact_weight
import Theorems.hex_d0.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_vogan_num


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hgap : StdGap ε lam) {μ : Fin n → ℝ} {w : M} (hw : w ∈ genSub E V) (hw0 : w ≠ 0)
    (hμ : IsKHWVec ε E μ w) :
    nsq (lowK ε lam + (2 : ℝ) • rhoC ε) ≤ nsq (μ + (2 : ℝ) • rhoC ε) := by
  by_cases hne : μ = lowK ε lam
  · rw [hne]
  · obtain ⟨hmono, h, hh, hbig⟩ := hgap
    obtain ⟨j, hnc, -, hcas⟩ := casimir_gap_at_noncompact_weight hE hU hV hc hmono hh hbig hw hw0 hμ hne
    have e : lowK ε lam + (μ - lowK ε lam) = μ := by abel
    have hv := vogan_num (Λ := lowK ε lam) (ν := μ - lowK ε lam) (j := j + 1) (by omega) hnc hbig
      (by rw [e]; push_cast; exact hcas)
    rwa [e] at hv
end ReciprocityTheory.ChartRestriction.DS
