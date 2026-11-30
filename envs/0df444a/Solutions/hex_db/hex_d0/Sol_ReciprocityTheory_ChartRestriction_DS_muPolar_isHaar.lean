-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.muPolar_isHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:42:49.595747+00:00
-- url     : https://prove2.me/submissions/710453b5-c18b-4df6-9901-70d54b874531

import Definitions.hex_c8.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarRight
import Definitions.hex_3a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarInv
import Definitions.hex_f6.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaarA
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Theorems.hex_49.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_fdph_apply
import Theorems.hex_a3.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_fdph_phi_continuous
import Theorems.hex_a3.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_fdph_preimage
import Theorems.hex_9a.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_fdph_toM_phi
import Theorems.hex_d4.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_muPolar_inv
import Theorems.hex_8b.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_muPolar_mul_right
import Theorems.hex_d0.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_polarM_isClosedEmbedding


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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) : (muPolar ε).IsHaarMeasure := by
  haveI hR : (muPolar ε).IsMulRightInvariant := ⟨fun g => muPolar_mul_right ε g⟩
  have hinv : (muPolar ε).inv = muPolar ε := muPolar_inv ε
  haveI hL : (muPolar ε).IsMulLeftInvariant := by
    rw [← hinv]; infer_instance

  have hsurj : Function.Surjective (fdphPhi ε) := by
    intro g
    have hg : toM g ∈ UJset ε := g.2
    refine ⟨polarInv ε ⟨toM g, hg⟩, ?_⟩
    have h := fdph_toM_phi ε (polarInv ε ⟨toM g, hg⟩)
    rw [polarM_polarInv] at h
    exact Subtype.ext (Units.ext h)
  haveI hF : IsFiniteMeasureOnCompacts (muPolar ε) := by
    refine ⟨fun K hK => ?_⟩
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    rw [fdph_apply ε hKm, ← fdph_preimage]
    exact ((polarM_isClosedEmbedding ε).isCompact_preimage
      (hK.image (by fun_prop))).measure_lt_top
  haveI hO : (muPolar ε).IsOpenPosMeasure := by
    refine ⟨fun U hU hne => ?_⟩
    rw [fdph_apply ε hU.measurableSet]
    exact ((hU.preimage (fdph_phi_continuous ε)).measure_ne_zero _
      (hne.preimage hsurj))
  exact {}
end ReciprocityTheory.ChartRestriction.DS
