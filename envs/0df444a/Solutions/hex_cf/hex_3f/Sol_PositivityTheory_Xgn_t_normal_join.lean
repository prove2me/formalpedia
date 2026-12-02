-- Prove2me | solution 1 for PositivityTheory.Xgn.t_normal_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:07:02.882945+00:00
-- url     : https://prove2.me/submissions/adcb4bd9-ffdf-44ff-a012-ae5f4855a942

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Definitions.hex_9d.hex_76.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_normal_join
import Theorems.hex_a1.hex_49.Thm_PositivityTheory_Xgn_A_normal_join_mem_intGrp
import Theorems.hex_6c.hex_f8.Thm_PositivityTheory_Xgn_A_normal_join_isIntegral_of_mem
import Theorems.hex_fc.hex_13.Thm_PositivityTheory_Xgn_A_normal_join_exists_span
import Theorems.hex_66.hex_d1.Thm_PositivityTheory_Xgn_A_normal_join_isIntegrallyClosedIn
import Theorems.hex_68.hex_18.Thm_PositivityTheory_Xgn_A_normal_join_fam
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_30.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_isModelOver_iff_72f2abf14dfc
import Theorems.hex_74.hex_55.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_mseg_join
import Theorems.hex_4d.hex_37.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_ratio_eq
import Theorems.hex_9a.hex_3b.Thm_PositivityTheory_Xgn_A_coherent_gens_mem_spanOver
import Theorems.hex_b3.hex_9f.Thm_PositivityTheory_Xgn_A_coherent_gens_spanOver_le
import Theorems.hex_88.hex_f6.Thm_PositivityTheory_Xgn_A_join_model_isModelOver_iff
import Theorems.hex_8f.hex_63.Thm_PositivityTheory_Xgn_t_chart_noeth_frac
import Theorems.hex_6a.hex_47.Thm_PositivityTheory_Xgn_t_coherent_gens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory.Xgn.A_normal_join PositivityTheory.Xgn.A_coherent_gens PositivityTheory.Xgn.A_chart_noeth_frac
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) [CharZero O] (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → fnField O x = ⊤ → ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (ι' : K' → Type) (_ : ∀ k, Fintype (ι' k)) (z : (Σ k, ι' k) → Ω), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d ∧ NormalCharts O (joinCoord x z) := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x _ d hx htop
  obtain ⟨hK, hx0, hinj, hT⟩ := (PositivityTheory.Xgn.A_join_model.isModelOver_iff x d).1 hx
  obtain ⟨-, hfrac, hjoin⟩ := PositivityTheory.Xgn.t_chart_noeth_frac O Ω K ι x
  have hfg : ∀ c, mseg x c ≠ 0 → ∃ S : Finset Ω, intGrp (chartRing O (mseg x) c) =
      spanOver (chartRing O (mseg x) c) (S : Set Ω) := by
    intro c hc
    have := hfrac htop c hc
    have : Algebra.FiniteType O (chartRing O (mseg x) c) :=
      (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    have : Algebra.EssFiniteType (chartRing O (mseg x) c) Ω :=
      .of_isLocalization Ω (nonZeroDivisors _)
    have := GlobalTheory.finite_integralClosure_of_injective O (chartRing O (mseg x) c) Ω hinj
    exact exists_span _
  obtain ⟨a, ha⟩ := PositivityTheory.Xgn.t_coherent_gens O Ω K ι x Ω _ (fam x) hfg
  obtain ⟨M, v, hv⟩ := ha a le_rfl
  let z : (Σ _ : Unit, Fin M) → Ω := fun p => v p.2
  obtain ⟨hf, hle⟩ := hjoin Unit (fun _ => Fin M) z
  have hz : ∃ j, v j ≠ 0 := by
    by_contra hn
    push Not at hn
    choose c hc using hx0
    have hc' : mseg x c ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc k
    have h1 : (1 : Ω) ∈ intGrp (chartRing O (mseg x) c) := isIntegral_one
    rw [hv c hc'] at h1
    have h2 := spanOver_le (L := ⊥) (chartRing O (mseg x) c)
      (S := Set.range fun j => (chartMon x c a)⁻¹ • v j)
      (fun a _ w hw => by rw [AddSubgroup.mem_bot.1 hw, smul_zero]; exact zero_mem _)
      (by rintro _ ⟨j, rfl⟩; simp [hn j]) h1
    exact one_ne_zero (AddSubgroup.mem_bot.1 h2)
  refine ⟨Unit, inferInstance, inferInstance, fun _ => Fin M, inferInstance, z, ?_, fun c' hc' => ?_⟩
  · refine (PositivityTheory.Xgn.A_join_model.isModelOver_iff (joinCoord x z) d).2 ⟨inferInstance, ?_, hinj, ?_⟩
    · rintro (k | k)
      · exact hx0 k
      · exact hz
    · rw [hf htop, ← htop]
      exact hT
  · obtain ⟨hc, hR⟩ := hle c' hc'
    have hj : ∀ t : ∀ k : K ⊕ Unit, Sum.elim ι (fun _ => Fin M) k,
        mseg (joinCoord x z) t = mseg x (restrictChart t) * v (t (.inr ())) := by
      intro t
      rw [mseg_join]
      simp [mseg, z]
    have hl : v (c' (.inr ())) ≠ 0 := by
      rw [hj] at hc'
      exact right_ne_zero_of_mul hc'
    have hm : chartMon x (restrictChart c') a ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ =>
        zpow_ne_zero _ (Finset.prod_ne_zero_iff.1 hc k (Finset.mem_univ k))
    have hw : ∀ j, IsIntegral (chartRing O (mseg x) (restrictChart c'))
        ((chartMon x (restrictChart c') a)⁻¹ * v j) := by
      intro j
      rw [← mem_intGrp, hv _ hc]
      exact mem_spanOver _ ⟨j, rfl⟩
    refine isIntegrallyClosedIn (chartRing O (mseg x) (restrictChart c')) _
      (mul_ne_zero (inv_ne_zero hm) hl) (hw _) (fun b hb => ?_) (fun b hb => ?_)
    · rw [← mem_intGrp, hv _ hc] at hb
      refine spanOver_le (L := (chartRing O (mseg (joinCoord x z)) c').toSubring.toAddSubgroup.comap
        (AddMonoidHom.mulLeft ((chartMon x (restrictChart c') a)⁻¹ * v (c' (.inr ())))⁻¹)) _
        (fun r hr w hw => ?_) ?_ hb
      · show _ * (r * w) ∈ chartRing O (mseg (joinCoord x z)) c'
        rw [mul_left_comm]
        exact mul_mem (hR hr) hw
      · rintro _ ⟨j, rfl⟩
        show _ * (_ * v j) ∈ chartRing O (mseg (joinCoord x z)) c'
        have e : ((chartMon x (restrictChart c') a)⁻¹ * v (c' (.inr ())))⁻¹ *
            ((chartMon x (restrictChart c') a)⁻¹ * v j) = v j / v (c' (.inr ())) := by
          field_simp
        rw [e]
        have e2 := ratio_eq (joinCoord x z) c' hc' (.inr ()) j
        have e3 : v j / v (c' (.inr ())) =
            mseg (joinCoord x z) (Function.update c' (.inr ()) j) / mseg (joinCoord x z) c' := e2.symm
        rw [e3]
        exact ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing (o := O) _ _ _
    · unfold chartRing at hb
      induction hb using Algebra.adjoin_induction with
      | mem b hb =>
        obtain ⟨t, rfl⟩ := hb
        refine ⟨1, ?_⟩
        have e : ((chartMon x (restrictChart c') a)⁻¹ * v (c' (.inr ()))) ^ 1 *
            (mseg (joinCoord x z) t / mseg (joinCoord x z) c') =
            (mseg x (restrictChart t) / mseg x (restrictChart c')) *
              ((chartMon x (restrictChart c') a)⁻¹ * v (t (.inr ()))) := by
          rw [hj, hj]
          field_simp
        simp only
        rw [e]
        exact (isIntegral_of_mem (ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing (o := O) _ _ _)).mul (hw _)
      | algebraMap r =>
        exact ⟨0, isIntegral_of_mem (by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r)⟩
      | add b₁ b₂ _ _ h₁ h₂ =>
        obtain ⟨n₁, h₁⟩ := h₁
        obtain ⟨n₂, h₂⟩ := h₂
        refine ⟨n₁ + n₂, ?_⟩
        have h := (((hw (c' (.inr ()))).pow n₂).mul h₁).add (((hw (c' (.inr ()))).pow n₁).mul h₂)
        have e : ∀ u : Ω, u ^ (n₁ + n₂) * (b₁ + b₂) = u ^ n₂ * (u ^ n₁ * b₁) + u ^ n₁ * (u ^ n₂ * b₂) :=
          fun u => by ring
        rw [e]
        exact h
      | mul b₁ b₂ _ _ h₁ h₂ =>
        obtain ⟨n₁, h₁⟩ := h₁
        obtain ⟨n₂, h₂⟩ := h₂
        refine ⟨n₁ + n₂, ?_⟩
        have e : ∀ u : Ω, u ^ (n₁ + n₂) * (b₁ * b₂) = u ^ n₁ * b₁ * (u ^ n₂ * b₂) := fun u => by ring
        rw [e]
        exact h₁.mul h₂
end PositivityTheory.Xgn
