-- Prove2me | solution 1 for SheetDecomposition.UnitZ.vdeg_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:29:57.369607+00:00
-- url     : https://prove2.me/submissions/058c762e-8126-4f01-8696-90fa37b1059a

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open SheetDecomposition.UnitZ
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ b, Fintype (ι b)]
omit [DecidableEq K]
namespace SheetDecomposition.UnitZ
theorem _root_.solution (O : ValuationSubring Ω) (y : (Σ b, ι b) → Ω) (c : ∀ b, ι b) (hc : ∀ b, y ⟨b, c b⟩ ≠ 0)
    (h : ∀ b i, y ⟨b, i⟩ / y ⟨b, c b⟩ ∈ O) (a : K → ℤ) : vdeg O y a = O.valuation (∏ b, y ⟨b, c b⟩ ^ a b) := by
  unfold vdeg
  rw [map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [map_zpow₀]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have h1 := (O.valuation_le_one_iff _).2 (h b i)
    calc O.valuation (y ⟨b, i⟩)
        = O.valuation (y ⟨b, i⟩ / y ⟨b, c b⟩) * O.valuation (y ⟨b, c b⟩) := by
          rw [← map_mul, div_mul_cancel₀ _ (hc b)]
      _ ≤ 1 * O.valuation (y ⟨b, c b⟩) := by gcongr
      _ = O.valuation (y ⟨b, c b⟩) := one_mul _
  · exact Finset.le_sup (f := fun i => O.valuation (y ⟨b, i⟩)) (Finset.mem_univ (c b))
end SheetDecomposition.UnitZ
