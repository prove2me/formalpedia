-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.tailBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:44.051739+00:00
-- url     : https://prove2.me/submissions/ddd88593-7be5-4d5f-ad6f-b83bd59c4a7c

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Theorems.hex_e4.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailEnergyBound
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_0a.hex_18.Thm_ReciprocityTheory_AnForm_M_projLine_continuous_of_smooth
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d5.hex_b2.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_interior_bdry_eq_empty
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_7a.hex_8b.Thm_ReciprocityTheory_AnForm_P_bdry_null
import Theorems.hex_7f.hex_fb.Thm_ReciprocityTheory_AnForm_P_cutoff
import Theorems.hex_1b.hex_6d.Thm_ReciprocityTheory_AnForm_P_maMeasure_congr_open
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
import Theorems.hex_7c.hex_b2.Thm_ReciprocityTheory_AnForm_P_rW_open
import Theorems.hex_4b.hex_ae.Thm_ReciprocityTheory_AnForm_P_tail_shells
import Theorems.hex_08.hex_92.Thm_ReciprocityTheory_AnForm_P_tail_transfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open ReciprocityTheory.AnForm.P.TailBoundAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : TailBoundStatement := by
  intro e X _ _ _ _ _ A Θ L s n m W hΘ hΘp hL hs hsnc hle
  classical
  obtain ⟨CE, hCE⟩ := tailEnergyBound A Θ L s m W hΘ hΘp hL hs hsnc hle
  refine ⟨16 * max CE 0, fun C₁ u hC₁ hu hpsh hbd R hR => ?_⟩
  have hrge : ∀ y, Real.exp 1 ≤ rW L s y := rW_ge L s hle
  obtain ⟨hrc, hro⟩ := rW_open A L s hL hs
  have hbc : IsOpen (bdry s)ᶜ := by
    have : (bdry s)ᶜ = ⋃ k : ℕ, {y | y ∉ bdry s ∧ rW L s y < k} := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := exists_nat_gt (rW L s y)
        exact ⟨k, hy, hk⟩
      · rintro ⟨k, hy, -⟩
        exact hy
    rw [this]
    exact isOpen_iUnion fun k => hro k
  have hbm : MeasurableSet (bdry s) := (isOpen_compl_iff.1 hbc).measurableSet
  have hrm : Measurable (rW L s) := by
    have heq : rW L s = (bdry s)ᶜ.piecewise (rW L s) (fun _ => Real.exp 1) := by
      funext y
      by_cases hy : y ∈ bdry s
      · have hy' : s y y = 0 := hy
        simp [Set.piecewise, hy, rW, logNormSec, hy']
      · simp [Set.piecewise, hy]
    rw [heq]
    exact ContinuousOn.measurable_piecewise hrc continuousOn_const hbm.compl
  have hu0 : ∀ i y, u i y ≤ 0 := by
    intro i y
    have hc : Continuous (u i) := projLine_continuous_of_smooth A (hu i)
    have hd : Dense (bdry s)ᶜ := interior_eq_empty_iff_dense_compl.1 (LeviFormBoundaryTopology.interior_bdry_eq_empty hs hsnc)
    have hcl : closure ((bdry s)ᶜ) ⊆ {y | u i y ≤ 0} :=
      closure_minimal (fun y hy => (hbd i y hy).2) (isClosed_le hc continuous_const)
    rw [hd.closure_eq] at hcl
    exact hcl (Set.mem_univ y)
  have hΘpsh : ∀ i, IsPsh A (Θ i) := fun i => TailBoundAlt.isPsh_of_isPosPot A _ (hΘp i)
  have hupot : ∀ i, IsPotential A (Θ i + LocPot.ofFun (u i)) :=
    fun i => isPotentialAdd A _ _ (hΘ i) (isPotential_ofFun A _ (hu i))
  set μ := maMeasure A (fun i => Θ i + LocPot.ofFun (u i)) with hμ
  haveI : IsFiniteMeasure μ := (maMeasure_thm A _ hupot hpsh).1
  have hK0 : 0 ≤ max CE 0 * (C₁ + 3) := mul_nonneg (le_max_right _ _) (by linarith)

  have hfirst : ∀ R' : ℝ, Real.exp 1 ≤ R' → μ (bdry s ∪ {y | R' ≤ rW L s y}) ≤
      ENNReal.ofReal (max CE 0 * (C₁ + 3) * Real.log R' / R') := by
    intro R' hR'
    have hR0 : 0 < R' := lt_of_lt_of_le (Real.exp_pos 1) hR'
    have hlogR : 1 ≤ Real.log R' := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hR'
    set M := C₁ * Real.log R' + 2 with hMdef
    have hM : 0 ≤ M := by positivity
    have hcut := fun i => cutoff A (Θ i) (u i) M (hΘ i) (hΘpsh i) (hu i) (hpsh i) (hu0 i) hM
    set v : Fin e → X → ℝ := fun i y => ReciprocityTheory.AnForm.A.regMax 1 ![u i y, -M] - 1 / 2 with hv
    have hvs : ∀ i, A.Smooth (v i) := fun i => (hcut i).1
    have hvpsh : ∀ i, IsPsh A (Θ i + LocPot.ofFun (v i)) := fun i => (hcut i).2.1
    have hvb : ∀ i y, -M - 1 ≤ v i y ∧ v i y ≤ 0 := fun i => (hcut i).2.2.1
    have hveq : ∀ i y, -M + 1 ≤ u i y → v i y = u i y - 1 / 2 := fun i => (hcut i).2.2.2
    have hvpot : ∀ i, IsPotential A (Θ i + LocPot.ofFun (v i)) :=
      fun i => isPotentialAdd A _ _ (hΘ i) (isPotential_ofFun A _ (hvs i))
    set μR := maMeasure A (fun i => Θ i + LocPot.ofFun (v i)) with hμR
    haveI : IsFiniteMeasure μR := (maMeasure_thm A _ hvpot hvpsh).1
    set V := {y | y ∉ bdry s ∧ rW L s y < R'} with hV
    have hagree : μ.restrict V = μR.restrict V := by
      refine maMeasure_congr_open A Θ u v V (hro R') fun i => ⟨-1 / 2, fun y hy => ?_⟩
      have hr := hrge y
      have hlog : Real.log (rW L s y) ≤ Real.log R' :=
        Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) hr) hy.2.le
      have h1 := (hbd i y hy.1).1
      have : -M + 1 ≤ u i y := by nlinarith
      rw [hveq i y this]; ring
    have hmass : μ Set.univ = μR Set.univ := by
      have key : ∀ (w : Fin e → X → ℝ), (∀ i, A.Smooth (w i)) →
          (∀ i, IsPsh A (Θ i + LocPot.ofFun (w i))) →
          (maMeasure A (fun i => Θ i + LocPot.ofFun (w i)) Set.univ).toReal =
            mInt A Θ (fun _ => 1) := by
        intro w hws hwp
        have hwpot : ∀ i, IsPotential A (Θ i + LocPot.ofFun (w i)) :=
          fun i => isPotentialAdd A _ _ (hΘ i) (isPotential_ofFun A _ (hws i))
        obtain ⟨hfin, hint⟩ := maMeasure_thm A _ hwpot hwp
        have h1 := hint (fun _ => 1) measurable_const
        have hI : MIntegrable A (fun i => Θ i + LocPot.ofFun (w i)) (fun _ => 1) :=
          h1.1.2 (integrable_const _)
        rw [← massIndep A Θ w hΘ hws, h1.2 hI, integral_const, smul_eq_mul, mul_one]
        rfl
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
        key u hu hpsh, key v hvs hvpsh]
    have htr := tail_transfer μ μR V (hro R') hagree hmass
    have hVc : Vᶜ = bdry s ∪ {y | R' ≤ rW L s y} := by
      ext y
      simp only [hV, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_not,
        not_lt]
    have hnull : μR (bdry s) = 0 := bdry_null A L s m W hL hs hsnc _ hvpot
    set T := (bdry s)ᶜ ∩ {y | R' ≤ rW L s y} with hT
    have hTm : MeasurableSet T := hbm.compl.inter (measurableSet_le measurable_const hrm)
    have hmark : ENNReal.ofReal R' * μR T ≤ ENNReal.ofReal (CE * (M + 1)) := by
      calc ENNReal.ofReal R' * μR T = ∫⁻ _ in T, ENNReal.ofReal R' ∂μR := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in T, ENNReal.ofReal (rW L s y) ∂μR :=
            lintegral_mono_ae ((ae_restrict_iff' hTm).2 (Filter.Eventually.of_forall
              fun y hy => ENNReal.ofReal_le_ofReal hy.2))
        _ ≤ ∫⁻ y in (bdry s)ᶜ, ENNReal.ofReal (rW L s y) ∂μR :=
            lintegral_mono_set Set.inter_subset_left
        _ ≤ _ := hCE M v hM hvs hvpsh hvb
    have hCM : CE * (M + 1) ≤ max CE 0 * (C₁ + 3) * Real.log R' := by
      have h1 : CE * (M + 1) ≤ max CE 0 * (M + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have h2 : M + 1 ≤ (C₁ + 3) * Real.log R' := by
        rw [hMdef]; nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right CE 0)
      linarith
    have hT' : μR T ≤ ENNReal.ofReal (max CE 0 * (C₁ + 3) * Real.log R' / R') := by
      rw [ENNReal.ofReal_div_of_pos hR0, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hR0))
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hmark.trans (ENNReal.ofReal_le_ofReal hCM)
    rw [← hVc, htr, hVc]
    calc μR (bdry s ∪ {y | R' ≤ rW L s y}) ≤ μR (bdry s ∪ T) := by
          apply measure_mono
          intro y hy
          by_cases hb : y ∈ bdry s
          · exact Or.inl hb
          · exact Or.inr ⟨hb, hy.resolve_left hb⟩
      _ ≤ μR (bdry s) + μR T := measure_union_le _ _
      _ ≤ _ := by rw [hnull, zero_add]; exact hT'
  refine ⟨(hfirst R hR).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have hR0 : 0 < R := lt_of_lt_of_le (Real.exp_pos 1) hR
    have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have : max CE 0 * (C₁ + 3) * Real.log R / R ≤ 16 * (max CE 0 * (C₁ + 3) * Real.log R / R) := by
      have : 0 ≤ max CE 0 * (C₁ + 3) * Real.log R / R := by positivity
      linarith
    calc _ ≤ _ := this
      _ = _ := by ring
  · have hsh := tail_shells (μ.restrict (bdry s)ᶜ) (rW L s) (max CE 0 * (C₁ + 3)) hrm hK0
      (fun R' hR' => by
        rw [Measure.restrict_apply (measurableSet_le measurable_const hrm)]
        refine (measure_mono ?_).trans (hfirst R' hR')
        intro y hy
        exact Or.inr hy.1) R hR
    rw [Measure.restrict_restrict (measurableSet_le measurable_const hrm), Set.inter_comm] at hsh
    refine hsh.trans (le_of_eq ?_)
    congr 1
    ring
end GlobalTheory.CompanionTheory.Ar.Giv
