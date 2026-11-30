-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.eq_zero_of_datumEmbedding_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:21.066493+00:00
-- url     : https://prove2.me/submissions/c45cd2ce-877e-4917-b9d1-9dc4a9d9c9c2

import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_c6.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_SingleMulJmComm
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Theorems.hex_cd.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_datumEmbedding
import Theorems.hex_b0.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_datumEmbedding_self_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
variable {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ) {v₀ : T.V} (hv₀ : v₀ ≠ 0) {v : T.V}
    (h : uniformisationL2 ε Ψ v₀ v = 0) : v = 0 := by
  have hst : ∀ k : S7.KG ε, ∀ u ∈ LinearMap.ker (datumEmbeddingToL2 hP v₀),
      ((T.τ k : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V) u ∈ LinearMap.ker (datumEmbeddingToL2 hP v₀) := by
    intro k u hu
    have hu' : uniformisationL2 ε Ψ v₀ u = 0 := LinearMap.mem_ker.1 hu
    apply LinearMap.mem_ker.2
    show uniformisationL2 ε Ψ v₀ (T.op k u) = 0
    rw [← rightRegular_datumEmbedding hP v₀ u k, hu', map_zero]
  rcases T.irred _ hst with hb | ht
  · have hm : v ∈ LinearMap.ker (datumEmbeddingToL2 hP v₀) := LinearMap.mem_ker.2 h
    rw [hb] at hm
    exact (Submodule.mem_bot ℂ).1 hm
  · have hm : v₀ ∈ LinearMap.ker (datumEmbeddingToL2 hP v₀) := by rw [ht]; trivial
    exact absurd (LinearMap.mem_ker.1 hm) (datumEmbedding_self_ne_zero hP hv₀)
end ReciprocityTheory.ChartRestriction.DS
