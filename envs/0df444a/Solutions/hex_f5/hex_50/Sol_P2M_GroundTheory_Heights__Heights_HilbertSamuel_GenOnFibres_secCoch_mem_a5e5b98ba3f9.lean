-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_mem_a5e5b98ba3f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:11.560079+00:00
-- url     : https://prove2.me/submissions/0a6b8e8f-390a-41e6-b2f5-fbf2c3bdf493

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_4b.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_unique_132ff10800f9
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2
import Theorems.hex_bd.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mem_locPart_479f3405b0be
import Theorems.hex_a0.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb
import Theorems.hex_64.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellChart_mem_d182b281da33
import Theorems.hex_6e.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellMon_mono_f8d3d71db184
import Theorems.hex_ce.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellRes_of_le_da3efbb3ed84
import Theorems.hex_0a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cechD_zero_eq_zero_2f833dfd3279
import Theorems.hex_05.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {S : Type} [CommRing S]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution {s : Ω} {a : K → ℤ} (hs : s ∈ chartLat y a 1) :
    secCoch y S s a ∈ KH.cechZc ι (KH.quotPart S (idealOver y S)) a 0 := by
  refine Submodule.mem_inf.mpr ⟨fun J _ => ?_, ?_⟩
  · unfold secCoch
    split_ifs with h
    · exact h.choose_spec.mem_locPart
    · exact zero_mem _
  · rw [Submodule.restrictScalars_mem, LinearMap.mem_ker]
    funext I
    refine cechD_zero_eq_zero _ I fun J J' hJ hJ' => ?_
    by_cases hz : ∃ k, ∃ i ∈ I.1 k, y ⟨k, i⟩ = 0
    · obtain ⟨k, i, hi, h0⟩ := hz
      haveI := subsingleton_loc (S := S) hi h0
      exact Subsingleton.elim _ _
    · push_neg at hz
      have hJc : ∀ k, y ⟨k, cellChart J k⟩ ≠ 0 := fun k => hz k _ (hJ k (cellChart_mem J k))
      have hJc' : ∀ k, y ⟨k, cellChart J' k⟩ ≠ 0 := fun k => hz k _ (hJ' k (cellChart_mem J' k))
      rw [cellRes_of_le (cellMon_mono hJ), cellRes_of_le (cellMon_mono hJ')]
      exact ((secCoch_spec hs J hJc).lift _).unique ((secCoch_spec hs J' hJc').lift _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
