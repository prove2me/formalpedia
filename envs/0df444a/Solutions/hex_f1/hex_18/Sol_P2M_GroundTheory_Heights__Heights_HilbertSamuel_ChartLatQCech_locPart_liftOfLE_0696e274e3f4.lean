-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_locPart_liftOfLE_0696e274e3f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:49:34.464238+00:00
-- url     : https://prove2.me/submissions/2024c3b2-baf4-45ec-851e-1d0a41b12877

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_62.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_liftOfLE_mk_ffe4601ae797
import Theorems.hex_d9.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_locPart_eq_mk_b59ce0c99bf2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
theorem _root_.solution {T T' : Submonoid (MRingOver ℚ ι)} (h : T ≤ T') {b : K → ℤ}
    {x : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T b) :
    LocalizedModule.liftOfLE T T' h x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T' b := by
  obtain ⟨m, t, β, ht, hm, rfl⟩ := locPart_eq_mk hx
  rw [liftOfLE_mk]
  exact Submodule.subset_span ⟨m, ⟨t, h t.2⟩, β, ht, hm, rfl⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
