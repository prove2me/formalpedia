-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Transport.haar_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:11:02.186166+00:00
-- url     : https://prove2.me/submissions/71a6b8ee-a4cb-4197-baf0-c68b31c5d335

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Theorems.hex_56.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_haarUniqueSF__4c40d0977e2d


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
open scoped InnerProductSpace NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.Transport
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Transport
theorem _root_.solution {k r : ℕ} {S : Set (Mat k r)} (hS : Formalism.FourierDecayAlt.B2.IsClosedSubgroup S)
    (hex : ∃ μ₀ : Measure (Mt k r), Formalism.FourierDecayAlt.B.IsHaarOn S μ₀) {μ μ' : Measure (Mt k r)}
    (hμ : Formalism.MainNotions.S.IsHaarOn S μ) (hμ' : Formalism.MainNotions.S.IsHaarOn S μ') :
    ∃ κ : ℝ, 0 < κ ∧ μ = ENNReal.ofReal κ • μ' := by
  obtain ⟨μ₀, h₀⟩ := hex
  obtain ⟨c, hc, hμc⟩ := ReciprocityTheory.ChartRestriction.DS.Mult1.haarUniqueSF' k r S μ₀ μ hS h₀ hμ
  obtain ⟨c', hc', hμc'⟩ := ReciprocityTheory.ChartRestriction.DS.Mult1.haarUniqueSF' k r S μ₀ μ' hS h₀ hμ'
  refine ⟨((c / c' : ℝ≥0) : ℝ), NNReal.coe_pos.2 (div_pos (pos_iff_ne_zero.2 hc) (pos_iff_ne_zero.2 hc')), ?_⟩
  rw [hμc, hμc', ENNReal.smul_def c, ENNReal.smul_def c', smul_smul, ENNReal.ofReal_coe_nnreal,
    ← ENNReal.coe_mul, div_mul_cancel₀ c hc']
end ReciprocityTheory.ChartRestriction.DS.Lap.Transport
