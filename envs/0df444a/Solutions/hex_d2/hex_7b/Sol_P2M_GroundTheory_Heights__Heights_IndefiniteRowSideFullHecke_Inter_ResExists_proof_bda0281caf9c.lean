-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ResExists_proof_bda0281caf9c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:02.15575+00:00
-- url     : https://prove2.me/submissions/231d9af6-6b72-487c-ac93-fe67df390c56

import Mathlib
import Definitions.hex_21.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StResExists
import Definitions.hex_24.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_JacMinorC
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_f3.hex_da.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjLogResCOfCR
import Definitions.hex_a7.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IfaceInh
import Definitions.hex_3f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PResExists
import Theorems.hex_3b.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_exists_forms_span_6c89b855d1b5
import Theorems.hex_64.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_eq_bot_of_isEmpty_c86166c7a777
import Theorems.hex_50.hex_50.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ringKrullDim_bot_of_isEmpty_a350a27755f3
import Theorems.hex_f1.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomogIdeal_iff_08bad36ad538
import Theorems.hex_5f.hex_90.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_exists_jacobian_minor_not_mem_charZero_0ff55ba28423
import Theorems.hex_6b.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isMultiHomog_det_pderiv_over_00a9f6074cf5
import Theorems.hex_7e.hex_ca.Thm_ReciprocityTheory_AnForm_R_algRes_of_logResStC
import Theorems.hex_32.hex_d1.Thm_ReciprocityTheory_AnForm_R_isRegularLocalRing_locAt_chart
import Theorems.hex_f4.hex_40.Thm_ReciprocityTheory_AnForm_R_projLogResC_of_C
import Theorems.hex_12.hex_71.Thm_ReciprocityTheory_AnForm_R_ringKrullDim_locAt_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace ResExists
theorem _root_.solution (h : ReciprocityTheory.AnForm.R.FinalTheorems.GFLogStC ∧ ReciprocityTheory.AnForm.R.FinalTheorems.FinTypeQE) :
    ResExists.Statement := by
  intro K _ _ ι _ P e hP
  obtain ⟨⟨hprime, hhom, -⟩, hdimP⟩ := hP
  rcases isEmpty_or_nonempty K with hK | hK
  ·
    have hP0 : P = ⊥ := eq_bot_of_isEmpty hprime
    subst hP0
    have he : e = 0 := by
      rw [ringKrullDim_bot_of_isEmpty, Fintype.card_eq_zero, add_zero] at hdimP
      exact_mod_cast hdimP.symm
    subst he
    exact ⟨⟨⊤, fun _ _ _ => Submodule.mem_top, fun h' => hprime.ne_top (top_le_iff.mp h'),
      emptyAlgRes⟩⟩
  · haveI := hprime
    obtain ⟨t, G, hG, hspan⟩ := exists_forms_span hhom
    have hdimQ : ∀ Q ∈ P.minimalPrimes,
        ringKrullDim (MRing ι ℂ ⧸ Q) = ((e + Fintype.card K : ℕ) : WithBot ℕ∞) := by
      intro Q hQ
      rw [Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff] at hQ
      rw [hQ]
      exact hdimP

    obtain ⟨a, b, hab⟩ := exists_jacobian_minor_not_mem_charZero P G hspan (e + Fintype.card K) hdimP
    obtain ⟨δ, hδ⟩ := isMultiHomog_det_pderiv_over (R := ℂ) G hG a b
    set d := Matrix.det (Matrix.of fun i j => pderiv (b j) (G (a i))) with hd
    have hPR : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal P :=
      ⟨Set.range G, by rintro _ ⟨i, rfl⟩; exact hG i, hspan.symm⟩
    have hDR : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (Ideal.span {d}) :=
      ⟨{d}, by rintro _ rfl; exact ⟨δ, hδ⟩, rfl⟩
    have hDN : NumbersDVR.IsMultiHomogIdeal (Ideal.span {d}) :=
      (Bridge.isMultiHomogIdeal_iff _).mpr ⟨{d}, by rintro _ rfl; exact ⟨δ, hδ⟩, rfl⟩
    have hnot : ¬ Ideal.span {d} ≤ P := fun hle => hab (hle (Ideal.subset_span rfl))
    have hcomp : ∀ Q ∈ P.minimalPrimes, ReciprocityTheory.AnForm.R.IsRelevant Q → ¬ Ideal.span {d} ≤ Q := by
      intro Q hQ _
      rw [Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff] at hQ
      rw [hQ]
      exact hnot

    have hsing : ∀ (p : (k : K) → ι k) (z : (Σ k, ι k) → ℂ),
        (∀ h ∈ ReciprocityTheory.AnForm.R.chartIdeal P p, eval z h = 0) →
        ¬ IsRegularLocalRing (ReciprocityTheory.AnForm.R.locAt (ReciprocityTheory.AnForm.R.chartIdeal P p) z) →
        ∀ f ∈ Ideal.span {d}, eval z f = 0 := by
      intro p z hz hnreg f hf
      have hdz : eval z d = 0 := by
        by_contra hne
        exact hnreg (ReciprocityTheory.AnForm.R.isRegularLocalRing_locAt_chart P e hdimQ G hG hspan p z hz a b hne)
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [map_mul, hdz, mul_zero]
    have hdim : ∀ (p : (k : K) → ι k) (z : (Σ k, ι k) → ℂ),
        (∀ h ∈ ReciprocityTheory.AnForm.R.chartIdeal P p, eval z h = 0) →
        ringKrullDim (ReciprocityTheory.AnForm.R.locAt (ReciprocityTheory.AnForm.R.chartIdeal P p) z) = e :=
      fun p z hz => ReciprocityTheory.AnForm.R.ringKrullDim_locAt_chart P hPR e hdimQ p z hz
    obtain ⟨R⟩ := ReciprocityTheory.AnForm.R.algRes_of_logResStC h.2 P (Ideal.span {d}) e hPR
      hprime.isRadical hDR hcomp hsing hdim
      (ReciprocityTheory.AnForm.R.projLogResC_of_C h.1 h.2 K ι P (Ideal.span {d}) hPR hDR hprime.isRadical
        hsing hcomp)
    exact ⟨⟨Ideal.span {d}, hDN, hnot, R⟩⟩
end ResExists
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
