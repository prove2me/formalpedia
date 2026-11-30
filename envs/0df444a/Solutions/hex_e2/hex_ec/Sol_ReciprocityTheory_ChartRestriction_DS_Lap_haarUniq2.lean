-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.haarUniq2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:00:12.231839+00:00
-- url     : https://prove2.me/submissions/8a9c78a5-ab6a-45fd-bf92-b30c27aa2a3d

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_fe.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSFA
import Definitions.hex_8b.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarUniq
import Theorems.hex_cf.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_eq_smul_of_sigmaFinite
import Theorems.hex_75.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_isMulLeftInvariant_comap
import Theorems.hex_db.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_map_comap_val
import Theorems.hex_e3.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_sigmaFinite_comap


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
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Mult1
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : HaarUniq2Statement := by
  intro k r U μ ν hU hμ hν
  haveI : Fact (Formalism.FourierDecayAlt.B2.IsClosedSubgroup U) := ⟨hU⟩
  obtain ⟨hμs, hμ0, hμc, hμl⟩ := hμ
  obtain ⟨hνs, hν0, hνc, hνl⟩ := hν
  have hμc' : μ (HaarSigmaFiniteUniqueness.Aset U)ᶜ = 0 := hμc
  have hνc' : ν (HaarSigmaFiniteUniqueness.Aset U)ᶜ = 0 := hνc
  haveI := hμs
  haveI := hνs
  haveI := HaarSigmaFiniteUniqueness.sigmaFinite_comap (U := U) μ
  haveI := HaarSigmaFiniteUniqueness.sigmaFinite_comap (U := U) ν
  haveI := HaarSigmaFiniteUniqueness.isMulLeftInvariant_comap μ hμc' hμl
  haveI := HaarSigmaFiniteUniqueness.isMulLeftInvariant_comap ν hνc' hνl
  have hμ0' : μ.comap (Subtype.val : HaarSigmaFiniteUniqueness.Aset U → Formalism.QuantumDeterminants.Mt k r) ≠ 0 := by
    intro h
    apply hμ0
    rw [← HaarSigmaFiniteUniqueness.map_comap_val μ hμc', h, Measure.map_zero]
  have hν0' : ν.comap (Subtype.val : HaarSigmaFiniteUniqueness.Aset U → Formalism.QuantumDeterminants.Mt k r) ≠ 0 := by
    intro h
    apply hν0
    rw [← HaarSigmaFiniteUniqueness.map_comap_val ν hνc', h, Measure.map_zero]
  obtain ⟨c, hc, hcE⟩ := HaarSigmaFiniteUniqueness.eq_smul_of_sigmaFinite _ _ hν0' hμ0'
  refine ⟨c, pos_iff_ne_zero.mpr hc, ?_⟩
  rw [← HaarSigmaFiniteUniqueness.map_comap_val ν hνc', hcE, Measure.map_smul, HaarSigmaFiniteUniqueness.map_comap_val μ hμc']
end ReciprocityTheory.ChartRestriction.DS.Lap
