-- Prove2me | solution 1 for SingularityLab.Analysis.LocalFlowData.eventuallyEq_of_solution
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:19:24.296198+00:00
-- url     : https://prove2.me/submissions/d927f992-380a-4ef5-8a88-336ee5f7bf01

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]





namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

private theorem mem_W (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F} (hx : x ∈ closedBall x₀ r)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) : α x t ∈ W :=
  D.hRW (D.mem x hx t ht)













end LocalFlowData

end SingularityLab.Analysis

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}







private theorem hasDerivAt_alpha (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasDerivAt (α x) (f (α x t)) t :=
  (D.deriv x hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)





/-- Local uniqueness at a parameter where a solution meets the flow. -/
private theorem __p2m_sourceProof_10580d855b36fe20 (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {σ : ℝ → F} {J : Set ℝ} (hJ : IsOpen J)
    (hσ : ∀ t ∈ J, HasDerivAt σ (f (σ t)) t) {t : ℝ} (htJ : t ∈ J)
    (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) (heq : σ t = α x t) : σ =ᶠ[𝓝 t] α x := by
  have hq : α x t ∈ W := D.mem_W hx (Ioo_subset_Icc_self ht)
  obtain ⟨K, s, hs, hK⟩ := (D.c1.contDiffAt (D.isOpen.mem_nhds hq)).exists_lipschitzOnWith
  have hs' : s ∈ 𝓝 (σ t) := by rw [heq]; exact hs
  apply ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => s) (K := K)
    (Eventually.of_forall fun _ => hK)
  · filter_upwards [hJ.mem_nhds htJ, (hσ t htJ).continuousAt.preimage_mem_nhds hs'] with u hu hus
    exact ⟨hσ u hu, hus⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht,
      (D.hasDerivAt_alpha hx ht).continuousAt.preimage_mem_nhds hs] with u hu hus
    exact ⟨D.hasDerivAt_alpha hx hu, hus⟩
  · exact heq



end LocalFlowData



end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_10580d855b36fe20) := @SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_10580d855b36fe20
