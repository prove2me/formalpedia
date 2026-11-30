-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA.coefficient_mem_lowest_K_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:17:51.880406+00:00
-- url     : https://prove2.me/submissions/4f2ab024-ac0c-4aa1-ba6c-9e33ed252086

import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_33.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDerivA
import Theorems.hex_9c.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_datumEmbedding_mem_Hlam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ) (v₀ v : T.V) :
    (⟨uniformisationL2 ε Ψ v₀ v, datumEmbedding_mem_Hlam hP v⟩ : Hlam ε Ψ v₀) ∈ lowKSubLam ε Ψ v₀ := by
  show _ ∈ Submodule.comap _ _
  rw [Submodule.mem_comap, Submodule.mem_map]
  exact ⟨⟨uniformisationL2 ε Ψ v₀ v, datumEmbedding_mem_smooth hP v₀ v⟩, Submodule.mem_comap.2 (Submodule.subset_span ⟨v, rfl⟩), rfl⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
