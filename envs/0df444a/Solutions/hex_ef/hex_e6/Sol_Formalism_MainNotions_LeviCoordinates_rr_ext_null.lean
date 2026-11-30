-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rr_ext_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:19.337207+00:00
-- url     : https://prove2.me/submissions/be8e21b8-b767-4917-a702-3d6129aa4cfa

import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
import Definitions.hex_8c.hex_36.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionCountCuspOfTrivialIdempotent
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_5c.hex_1b.Thm_Formalism_MainNotions_LeviCoordinates_rr_rep_spec
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) (Fv : X.L2) (h0 : (Fv : X.I.GA → ℂ) =ᵐ[X.μ] 0) :
    (X.I.muA X.μf) {y | X.I.ext Fv y ≠ 0} = 0 := by
  obtain ⟨hH, hF, -⟩ := hd
  have := hH
  have : (X.I.muA X.μf).IsMulLeftInvariant := rr_muA_left X.I X.μf
  have hfd := rr_FD_of X.I X.μf X.fund hF
  set Z₀ : Set X.I.GA := {t | (Fv : X.I.GA → ℂ) t ≠ 0} with hZ₀
  have hz : (X.I.muA X.μf) (Z₀ ∩ X.fund) = 0 := by
    rw [← Measure.restrict_apply' hF.1]
    exact h0
  have hsub : {y | X.I.ext Fv y ≠ 0} ⊆ ⋃ γ : rr_GF X.I, (fun y => (γ : X.I.GA) * y) ⁻¹' (Z₀ ∩ X.fund) := by
    intro y hy
    obtain ⟨γ, h1, h2, h3⟩ := rr_rep_spec hfd y
    refine mem_iUnion.2 ⟨⟨γ, h1⟩, ?_, h3⟩
    show (Fv : X.I.GA → ℂ) (γ * y) ≠ 0
    rw [← h2]
    exact hy
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]; intro γ
  rw [measure_preimage_mul]; exact hz
end Formalism.MainNotions.LeviCoordinates
