-- Prove2me | solution 1 for BauerleRiederMDP.PDMDP.PD.measurable_flow_relaxedRule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:53:58.558223+00:00
-- url     : https://prove2.me/submissions/b5490841-8f5e-4a4b-9ceb-783615bc947b

import Mathlib
import Definitions.hex_0f.hex_5b.Def_BauerleRiederMDP_PDMDP_Model_ConvexLinearConcave
import Definitions.hex_6c.hex_de.Def_BauerleRiederMDP_PDMDP_JumpModel_ContinuityCompactness
import Definitions.hex_c8.hex_dd.Def_BauerleRiederMDP_PDMDP_JumpModel_IsUpperBounding
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_d3.hex_07.Def_BauerleRiederMDP_PDMDP_JumpModel_UncontrolledFlow
open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
namespace BauerleRiederMDP.PDMDP.PD
structure StageBounds {S Act : Type*} [MeasurableSpace S] (D : StageModel S Act) (b : S → ℝ)
    (cr α : ℝ) : Prop where
  b_meas : Measurable b
  b_nonneg : ∀ x, 0 ≤ b x
  cr_nonneg : 0 ≤ cr
  α_nonneg : 0 ≤ α
  α_lt : α < 1
  rew_le : ∀ x a, D.rew x a ≤ ((cr * b x : ℝ) : EReal)
  kern_b : ∀ x a, ∫⁻ z, ENNReal.ofReal (b z) ∂(D.kern x a) ≤ ENNReal.ofReal (α * b x)
  kern_finite : ∀ x a, IsFiniteMeasure (D.kern x a)
noncomputable def _root_.BauerleRiederMDP.PDMDP.DecisionRule.toRelaxed {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (f : DecisionRule S U) : RelaxedDecisionRule S U :=
  ⟨Kernel.deterministic f.1 f.2, inferInstance⟩
theorem _root_.BauerleRiederMDP.PDMDP.DecisionRule.toRelaxed_control {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (f : DecisionRule S U) (x : S) : f.toRelaxed.control x = (f.control x).toRelaxed := by
  apply Subtype.ext
  ext t s hs
  simp [RelaxedDecisionRule.control, DecisionRule.toRelaxed, ControlFn.toRelaxed,
    DecisionRule.control, Kernel.comap_apply, Kernel.deterministic_apply]
section stage
variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [MeasurableSpace U]
theorem stage_J_eq (M : JumpModel E U) :
    ∀ (n : ℕ) (π : ℕ → E → ControlFn U) (x : E),
      M.stage.J n π x = M.relaxedStage.J n (fun k y => (π k y).toRelaxed) x
  | 0, _, _ => rfl
  | n + 1, π, x => by
    simp only [StageModel.J, StageModel.L]
    have : (M.stage.J n fun k => π (k + 1)) = M.relaxedStage.J n (fun k y => (π (k + 1) y).toRelaxed) :=
      funext fun y => stage_J_eq M n _ y
    rw [this]
    rfl
theorem stage_Jinf_eq (M : JumpModel E U) (π : ℕ → E → ControlFn U) (x : E) :
    M.stage.Jinf π x = M.relaxedStage.Jinf (fun k y => (π k y).toRelaxed) x := by
  simp only [StageModel.Jinf]
  congr 1
  funext n
  exact stage_J_eq M n π x
theorem stage_L_eq (M : JumpModel E U) (v : E → EReal) (x : E) (α : ControlFn U) :
    M.stage.L v x α = M.relaxedStage.L v x α.toRelaxed := rfl
end stage
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory Filter Topology
namespace BauerleRiederMDP.PDMDP.PD
namespace Sel
theorem usc_iSup_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X × Y → EReal} (hg : UpperSemicontinuous g) {C : Set Y} (hC : IsCompact C) :
    UpperSemicontinuous fun x => ⨆ y ∈ C, g (x, y) := by
  intro x0 c hc
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have hP : ∀ y ∈ C, ∀ᶠ z : X × Y in 𝓝 (x0, y), g (z.1, z.2) < c' := by
    intro y hy
    have : g (x0, y) < c' := lt_of_le_of_lt (le_iSup₂ (f := fun y _ => g (x0, y)) y hy) h1
    exact hg (x0, y) c' this
  filter_upwards [hC.eventually_forall_of_forall_eventually (P := fun x y => g (x, y) < c') hP]
    with x hx
  exact lt_of_le_of_lt (iSup₂_le fun y hy => (hx y hy).le) h2
theorem measurable_sInf_nat {X : Type*} [MeasurableSpace X] (P : X → ℕ → Prop)
    (hP : ∀ k, MeasurableSet {x | P x k}) : Measurable fun x => sInf {k | P x k} := by
  classical
  let p : X → ℕ → Prop := fun x k => P x k ∨ ∀ j, ¬ P x j
  have hp : ∀ x, ∃ N, p x N := by
    intro x
    by_cases h : ∃ j, P x j
    · obtain ⟨j, hj⟩ := h; exact ⟨j, Or.inl hj⟩
    · push Not at h; exact ⟨0, Or.inr h⟩
  have hm : ∀ k, MeasurableSet {x | p x k} := by
    intro k
    have e2 : {x | ∀ j, ¬ P x j} = ⋂ j, {x | P x j}ᶜ := by ext x; simp
    have h2 : MeasurableSet {x | ∀ j, ¬ P x j} := by
      rw [e2]; exact MeasurableSet.iInter fun j => (hP j).compl
    exact (hP k).union h2
  have heq : (fun x => sInf {k | P x k}) = fun x => Nat.find (hp x) := by
    funext x
    by_cases h : ∃ j, P x j
    · have e : {k | p x k} = {k | P x k} := by
        ext k; simp only [Set.mem_ofPred_eq, p]
        constructor
        · rintro (h1 | h1)
          · exact h1
          · obtain ⟨j, hj⟩ := h; exact absurd hj (h1 j)
        · exact Or.inl
      rw [← e]
      exact (Nat.sInf_def (hp x)).trans (by congr)
    · push Not at h
      have e1 : {k | P x k} = ∅ := by ext k; simp [h k]
      rw [e1, Nat.sInf_empty]
      symm
      rw [Nat.find_eq_zero]
      exact Or.inr h
  rw [heq]
  exact measurable_find hp hm
noncomputable def digits {X : Type*} (Good : List ℕ → X → Prop) : ℕ → X → List ℕ
  | 0, _ => []
  | n + 1, x => digits Good n x ++ [sInf {i | Good (digits Good n x ++ [i]) x}]
theorem digits_length {X : Type*} (Good : List ℕ → X → Prop) :
    ∀ n x, (digits Good n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [digits, digits_length Good n x]
theorem digits_prefix {X : Type*} (Good : List ℕ → X → Prop) (n : ℕ) :
    ∀ k x, ∃ t, digits Good (n + k) x = digits Good n x ++ t
  | 0, x => ⟨[], by simp⟩
  | k + 1, x => by
    obtain ⟨t, ht⟩ := digits_prefix Good n k x
    refine ⟨t ++ [sInf {i | Good (digits Good (n + k) x ++ [i]) x}], ?_⟩
    rw [← Nat.add_assoc, digits, ht, List.append_assoc]
theorem measurableSet_digits_eq {X : Type*} [MeasurableSpace X] (Good : List ℕ → X → Prop)
    (hG : ∀ s, MeasurableSet {x | Good s x}) :
    ∀ n (s : List ℕ), MeasurableSet {x | digits Good n x = s}
  | 0, s => by
    by_cases h : ([] : List ℕ) = s
    · simp [digits, h]
    · simp [digits, h]
  | n + 1, t => by
    have e : {x | digits Good (n + 1) x = t} =
        ⋃ s : List ℕ, ⋃ i : ℕ, ⋃ (_ : s ++ [i] = t),
          {x | digits Good n x = s} ∩
            (fun x => sInf {k | Good (s ++ [k]) x}) ⁻¹' {i} := by
      ext x
      simp only [digits, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro h
        exact ⟨_, _, h, rfl, rfl⟩
      · rintro ⟨s, i, hst, hs, hi⟩
        rw [hs, hi, hst]
    rw [e]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => (measurableSet_digits_eq Good hG n s).inter ?_
    exact measurable_sInf_nat (fun x k => Good (s ++ [k]) x) (fun k => hG _)
      (measurableSet_singleton i)
end Sel
open Sel in
theorem exists_measurable_argmax {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : X × Y → EReal) (hg : UpperSemicontinuous g) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, g (x, f x) = ⨆ y, g (x, y) := by
  classical
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Y
  set r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  set m : X → EReal := fun x => ⨆ y, g (x, y) with hm
  have hmu : UpperSemicontinuous m := by
    have := usc_iSup_mem hg (isCompact_univ (X := Y))
    simpa [iSup_univ] using this
  have hgx : ∀ x, UpperSemicontinuous fun y => g (x, y) := fun x =>
    hg.comp (f := g) (g := fun y : Y => (x, y)) (continuous_const.prodMk continuous_id)
  set K : List ℕ → Set Y := fun s =>
    {y | ∀ j < s.length, dist y (u (s.getD j 0)) ≤ r (j + 1)} with hK
  have hKclosed : ∀ s, IsClosed (K s) := by
    intro s
    have : K s = ⋂ j, ⋂ (_ : j < s.length), Metric.closedBall (u (s.getD j 0)) (r (j + 1)) := by
      ext y
      simp only [hK, Set.mem_iInter, Metric.mem_closedBall]
      rfl
    rw [this]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isClosed_closedBall
  have hKmono : ∀ s t, K (s ++ t) ⊆ K s := by
    intro s t y hy j hj
    have := hy j (by simp; omega)
    rwa [List.getD_append _ _ _ _ hj] at this
  have hKsnoc : ∀ s i y, y ∈ K s → dist y (u i) ≤ r (s.length + 1) → y ∈ K (s ++ [i]) := by
    intro s i y hy hi j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj]; exact hy j hj
    · subst hj
      simpa using hi
  set Good : List ℕ → X → Prop := fun s x => ∃ y ∈ K s, g (x, y) = m x with hGood
  have hGmeas : ∀ s, MeasurableSet {x | Good s x} := by
    intro s
    by_cases hne : (K s).Nonempty
    · have hc : IsCompact (K s) := (hKclosed s).isCompact
      have e : {x | Good s x} = {x | m x ≤ ⨆ y ∈ K s, g (x, y)} := by
        ext x
        simp only [Set.mem_ofPred_eq, hGood]
        constructor
        · rintro ⟨y, hy, hgy⟩
          rw [← hgy]
          exact le_iSup₂ (f := fun y _ => g (x, y)) y hy
        · intro h
          obtain ⟨a, ha, hmax⟩ := ((hgx x).upperSemicontinuousOn (K s)).exists_isMaxOn hne hc
          refine ⟨a, ha, le_antisymm (le_iSup (fun y => g (x, y)) a) ?_⟩
          exact h.trans (iSup₂_le fun y hy => hmax hy)
      rw [e]
      exact measurableSet_le hmu.measurable (usc_iSup_mem hg hc).measurable
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have e : {x | Good s x} = ∅ := by
        ext x; simp [hGood, hne]
      rw [e]; exact MeasurableSet.empty
  set D := digits Good with hD
  have hGoodD : ∀ n x, Good (D n x) x := by
    intro n x
    induction n with
    | zero =>
      obtain ⟨a, -, hmax⟩ := ((hgx x).upperSemicontinuousOn Set.univ).exists_isMaxOn
        Set.univ_nonempty isCompact_univ
      refine ⟨a, ?_, le_antisymm (le_iSup (fun y => g (x, y)) a) (iSup_le fun y => hmax trivial)⟩
      intro j hj
      simp [hD, digits] at hj
    | succ n ih =>
      obtain ⟨y, hy, hgy⟩ := ih
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu y (r ((D n x).length + 1)) (hrpos _)
      have hmem : i ∈ {i | Good (D n x ++ [i]) x} :=
        ⟨y, hKsnoc _ i y hy hi.le, hgy⟩
      have := Nat.sInf_mem ⟨i, hmem⟩
      simpa [hD, digits] using this
  set c : ℕ → X → Y := fun n x => u ((D (n + 1) x).getD n 0) with hc
  have hcmeas : ∀ n, Measurable (c n) := by
    intro n B _
    have e : c n ⁻¹' B = ⋃ s ∈ {s : List ℕ | u (s.getD n 0) ∈ B}, {x | D (n + 1) x = s} := by
      ext x; simp [hc]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s _ =>
      measurableSet_digits_eq Good hGmeas (n + 1) s
  choose y hyK hyg using fun n x => hGoodD (n + 1) x
  have hdist1 : ∀ n x, dist (y n x) (c n x) ≤ r (n + 1) := by
    intro n x
    exact hyK n x n (by rw [digits_length]; omega)
  have hdist2 : ∀ n k x, dist (y (n + k) x) (c n x) ≤ r (n + 1) := by
    intro n k x
    obtain ⟨t, ht⟩ := digits_prefix Good (n + 1) k x
    have h1 : y (n + k) x ∈ K (D (n + 1) x) := by
      apply hKmono _ t
      have := hyK (n + k) x
      have ht' : D (n + 1 + k) x = D (n + 1) x ++ t := ht
      rwa [show n + k + 1 = n + 1 + k by omega, ht'] at this
    exact h1 n (by rw [digits_length]; omega)
  have hr_succ : ∀ n, r (n + 1) = r n / 2 := fun n => by simp [hr, pow_succ]; ring
  have hcc : ∀ n k x, dist (c (n + k) x) (c n x) ≤ r n := by
    intro n k x
    calc dist (c (n + k) x) (c n x) ≤ dist (c (n + k) x) (y (n + k) x) + dist (y (n + k) x) (c n x) :=
          dist_triangle _ _ _
      _ ≤ r (n + k + 1) + r (n + 1) := by
          rw [dist_comm]; exact add_le_add (hdist1 _ _) (hdist2 _ _ _)
      _ ≤ r (n + 1) + r (n + 1) := by
          have : r (n + k + 1) ≤ r (n + 1) := by
            simp only [hr]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
      _ = r n := by rw [hr_succ]; ring
  have hcauchy : ∀ x, CauchySeq fun n => c n x := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact lt_of_le_of_lt (hcc N k x) hN
  have hlim : ∀ x, Tendsto (fun n => c n x) atTop (𝓝 (limUnder atTop fun n => c n x)) :=
    fun x => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x))
  refine ⟨fun x => limUnder atTop fun n => c n x,
    measurable_of_tendsto_metrizable hcmeas (tendsto_pi_nhds.mpr hlim), fun x => ?_⟩
  have hylim : Tendsto (fun n => y n x) atTop (𝓝 (limUnder atTop fun n => c n x)) := by
    refine tendsto_of_tendsto_of_dist (hlim x) ?_
    have hb : Tendsto (fun n => r (n + 1)) atTop (𝓝 0) := by
      simp only [hr]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [dist_comm]; exact hdist1 n x) hb
  have hclosed := (hgx x).isClosed_preimage (m x)
  have hmem := hclosed.mem_of_tendsto hylim (Eventually.of_forall fun n => (hyg n x).ge)
  exact le_antisymm (le_iSup (fun y => g (x, y)) _) hmem
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace BauerleRiederMDP.PDMDP.PD
variable {U : Type*} [MeasurableSpace U]
theorem measurable_negLog_unitInterval :
    Measurable fun s : unitInterval => -Real.log (s : ℝ) :=
  (Real.measurable_log.comp measurable_subtype_coe).neg
noncomputable def youngKernel (α : RelaxedControl U) : Kernel unitInterval U :=
  α.1.comap (fun s : unitInterval => -Real.log (s : ℝ)) measurable_negLog_unitInterval
instance (α : RelaxedControl U) : IsMarkovKernel (youngKernel α) := by
  have := α.2
  unfold youngKernel
  infer_instance
noncomputable def youngMeas (α : RelaxedControl U) : ProbabilityMeasure (unitInterval × U) :=
  ⟨(volume : Measure unitInterval) ⊗ₘ youngKernel α, by infer_instance⟩
namespace Yg
noncomputable def T (t : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one (Real.exp (-t))
theorem continuous_T : Continuous T :=
  continuous_projIcc.comp (Real.continuous_exp.comp continuous_neg)
theorem measurable_T : Measurable T := continuous_T.measurable
theorem T_coe {t : ℝ} (ht : 0 ≤ t) : ((T t : unitInterval) : ℝ) = Real.exp (-t) := by
  have hx : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  simp only [T, Set.projIcc_of_mem _ hx]
theorem negLog_T {t : ℝ} (ht : 0 ≤ t) : -Real.log (T t : ℝ) = t := by
  rw [T_coe ht, Real.log_exp]; ring
theorem T_negLog (s : unitInterval) (hs : 0 < (s : ℝ)) : T (-Real.log s) = s := by
  apply Subtype.ext
  have : Real.log s ≤ 0 := Real.log_nonpos s.2.1 s.2.2
  rw [T_coe (by linarith), neg_neg, Real.exp_log hs]
noncomputable def timeM : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (Real.exp (-t))
theorem image_expNeg : (fun t : ℝ => Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by simp at hx; linarith)⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨-Real.log y, ?_, ?_⟩
    · simp only [Set.mem_Ioi]; linarith [Real.log_neg hy0 hy1]
    · simp [Real.exp_log hy0]
theorem map_T : timeM.map T = (volume : Measure unitInterval) := by
  ext A hA
  rw [Measure.map_apply measurable_T hA, unitInterval.volume_apply]
  set B : Set ℝ := Subtype.val '' A with hBdef
  have hB : MeasurableSet B := unitInterval.measurableEmbedding_coe.measurableSet_image.2 hA
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
    (f := fun t => Real.exp (-t)) (f' := fun t => Real.exp (-t) * (-1)) measurableSet_Ioi
    (fun x _ => ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt)
    ((Real.exp_injective.comp neg_injective).injOn) (B.indicator 1)
  rw [image_expNeg] at hcv
  have hBsub : B ⊆ Set.Icc 0 1 := by
    rintro _ ⟨a, -, rfl⟩; exact a.2
  have hL : ∫⁻ x in Set.Ioo (0 : ℝ) 1, B.indicator 1 x = volume B := by
    rw [setLIntegral_congr Ioo_ae_eq_Icc, lintegral_indicator_one hB,
      Measure.restrict_apply hB, Set.inter_eq_left.2 hBsub]
  rw [hL] at hcv
  rw [hcv, timeM, withDensity_apply _ (measurable_T hA), ← lintegral_indicator (measurable_T hA)]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [Set.mem_Ioi] at hx
  have habs : |Real.exp (-x) * (-1)| = Real.exp (-x) := by
    rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [habs]
  have hiff : Real.exp (-x) ∈ B ↔ x ∈ T ⁻¹' A := by
    rw [Set.mem_preimage, hBdef]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : T x = a := Subtype.ext (by rw [T_coe hx.le, hax])
      rw [this]; exact ha
    · intro h; exact ⟨T x, h, T_coe hx.le⟩
  by_cases h : x ∈ T ⁻¹' A
  · rw [Set.indicator_of_mem (hiff.2 h), Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem (fun h' => h (hiff.1 h')), Set.indicator_of_notMem h]; simp
theorem lintegral_unitInterval (f : unitInterval → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * f (T t) := by
  rw [← map_T, lintegral_map hf measurable_T, timeM]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hf.comp measurable_T)
theorem integral_unitInterval (F : unitInterval → ℝ) (hF : AEStronglyMeasurable F volume) :
    ∫ s, F s = ∫ t in Set.Ioi 0, Real.exp (-t) * F (T t) := by
  rw [← map_T] at hF ⊢
  rw [integral_map measurable_T.aemeasurable hF, timeM,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
theorem lintegral_youngMeas (β : RelaxedControl U) (G : unitInterval × U → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ p, G p ∂(youngMeas β : Measure (unitInterval × U)) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * ∫⁻ u, G (T t, u) ∂(β.1 t) := by
  show ∫⁻ p, G p ∂((volume : Measure unitInterval) ⊗ₘ youngKernel β) = _
  rw [Measure.lintegral_compProd hG, lintegral_unitInterval _ hG.lintegral_kernel_prod_right']
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [youngKernel, Kernel.comap_apply, negLog_T (le_of_lt ht)]
theorem integral_youngMeas (β : RelaxedControl U) (H : unitInterval × U → ℝ)
    (hH : Measurable H) (hint : Integrable H (youngMeas β : Measure (unitInterval × U))) :
    ∫ p, H p ∂(youngMeas β : Measure (unitInterval × U)) =
      ∫ t in Set.Ioi 0, Real.exp (-t) * ∫ u, H (T t, u) ∂(β.1 t) := by
  show ∫ p, H p ∂((volume : Measure unitInterval) ⊗ₘ youngKernel β) = _
  rw [Measure.integral_compProd hint,
    integral_unitInterval _ hH.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [youngKernel, Kernel.comap_apply, negLog_T (le_of_lt ht)]
noncomputable def wt (w : ℝ × U → ℝ) (p : unitInterval × U) : ℝ :=
  w (-Real.log (p.1 : ℝ), p.2) / (p.1 : ℝ)
theorem wt_T (w : ℝ × U → ℝ) {t : ℝ} (ht : 0 < t) (u : U) :
    wt w (T t, u) = w (t, u) / Real.exp (-t) := by
  simp [wt, T_coe ht.le]
theorem enorm_wt_sub (w : ℝ × U → ℝ) (g : unitInterval × U → ℝ) {t : ℝ} (ht : 0 < t) (u : U) :
    ENNReal.ofReal (Real.exp (-t)) * ‖wt w (T t, u) - g (T t, u)‖ₑ =
      ‖w (t, u) - Real.exp (-t) * g (T t, u)‖ₑ := by
  rw [wt_T w ht, ← Real.enorm_of_nonneg (Real.exp_pos _).le, ← enorm_mul]
  congr 1
  have := (Real.exp_pos (-t)).ne'
  field_simp
theorem enorm_wt (w : ℝ × U → ℝ) {t : ℝ} (ht : 0 < t) (u : U) :
    ENNReal.ofReal (Real.exp (-t)) * ‖wt w (T t, u)‖ₑ = ‖w (t, u)‖ₑ := by
  simpa using enorm_wt_sub w 0 ht u
variable [TopologicalSpace U]
theorem measurable_of_car [TopologicalSpace.MetrizableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) : Measurable w := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (u : U) (t : ℝ) => w (t, u))
    (fun t => hw.1 t) (fun u => hw.2.1 u)
  have e : w = Function.uncurry (fun (u : U) (t : ℝ) => w (t, u)) ∘ Prod.swap := by
    funext p; rfl
  rw [e]; exact h.comp measurable_swap
theorem measurable_wt [TopologicalSpace.MetrizableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) : Measurable (wt w) :=
  ((measurable_of_car hw).comp
    ((measurable_negLog_unitInterval.comp measurable_fst).prodMk measurable_snd)).div
    (measurable_subtype_coe.comp measurable_fst)
theorem lintegral_enorm_le (β : RelaxedControl U) (H : unitInterval × U → ℝ) (hH : Measurable H) :
    ∫⁻ p, ‖H p‖ₑ ∂(youngMeas β : Measure (unitInterval × U)) ≤
      ∫⁻ t in Set.Ioi 0, ⨆ u, ENNReal.ofReal (Real.exp (-t)) * ‖H (T t, u)‖ₑ := by
  rw [lintegral_youngMeas β _ hH.enorm]
  refine lintegral_mono fun t => ?_
  rw [← ENNReal.mul_iSup]
  gcongr
  haveI := β.2
  calc ∫⁻ u, ‖H (T t, u)‖ₑ ∂(β.1 t) ≤ ∫⁻ _u, (⨆ u', ‖H (T t, u')‖ₑ) ∂(β.1 t) :=
        lintegral_mono fun u => le_iSup (fun u' => ‖H (T t, u')‖ₑ) u
    _ = ⨆ u', ‖H (T t, u')‖ₑ := by simp [lintegral_const]
theorem integrable_wt [TopologicalSpace.MetrizableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) (β : RelaxedControl U) :
    Integrable (wt w) (youngMeas β : Measure (unitInterval × U)) := by
  refine ⟨(measurable_wt hw).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_enorm_le β _ (measurable_wt hw)) ?_
  calc _ = ∫⁻ t in Set.Ioi 0, ⨆ u, ENNReal.ofReal |w (t, u)| := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        exact iSup_congr fun u => by rw [enorm_wt w ht, Real.enorm_eq_ofReal_abs]
    _ < ⊤ := hw.2.2
theorem Phi_eq [TopologicalSpace.MetrizableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) (β : RelaxedControl U) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ u, w (t, u) ∂(β.1 t) =
      ∫ p, wt w p ∂(youngMeas β : Measure (unitInterval × U)) := by
  rw [integral_youngMeas β _ (measurable_wt hw) (integrable_wt hw β)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [wt_T w ht, integral_div]
  have := (Real.exp_pos (-t)).ne'
  field_simp
theorem continuous_Phi {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) :
    Continuous fun α : RelaxedControl U => ∫ t in Set.Ioi (0 : ℝ), ∫ u, w (t, u) ∂(α.1 t) :=
  continuous_iInf_dom (i := ⟨w, hw⟩) continuous_induced_dom
noncomputable def wf (f : unitInterval × U →ᵇ ℝ) (p : ℝ × U) : ℝ :=
  Real.exp (-p.1) * f (T p.1, p.2)
theorem lintegral_expNeg : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
  have := lintegral_unitInterval (fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at this
  exact this.symm
theorem isCar_wf [OpensMeasurableSpace U] (f : unitInterval × U →ᵇ ℝ) : IsStrongCaratheodory (wf f) := by
  refine ⟨fun t => ?_, fun u => ?_, ?_⟩
  · show Continuous fun u => Real.exp (-t) * f (T t, u)
    exact continuous_const.mul (f.continuous.comp (continuous_const.prodMk continuous_id))
  · show Measurable fun t => Real.exp (-t) * f (T t, u)
    exact (Real.continuous_exp.comp continuous_neg).measurable.mul
      ((f.continuous.comp (continuous_T.prodMk continuous_const)).measurable)
  · calc ∫⁻ t in Set.Ioi 0, ⨆ u, ENNReal.ofReal |wf f (t, u)|
        ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal ‖f‖ * ENNReal.ofReal (Real.exp (-t)) := by
          refine lintegral_mono fun t => iSup_le fun u => ?_
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [wf, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm _)
            (Real.exp_pos _).le
      _ = ENNReal.ofReal ‖f‖ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_expNeg, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
theorem Phi_wf [OpensMeasurableSpace U] [BorelSpace U] (f : unitInterval × U →ᵇ ℝ) (β : RelaxedControl U) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ u, wf f (t, u) ∂(β.1 t) =
      ∫ p, f p ∂(youngMeas β : Measure (unitInterval × U)) := by
  rw [integral_youngMeas β f f.continuous.measurable (f.integrable _)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  simp only [wf, integral_const_mul]
theorem continuous_youngMeas [OpensMeasurableSpace U] [BorelSpace U] :
    Continuous (youngMeas (U := U)) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun f => ?_
  have := continuous_Phi (isCar_wf f)
  convert this using 1
  funext β
  exact (Phi_wf f β).symm
theorem pou {X : Type*} [MetricSpace X] [CompactSpace X] (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : Finset X) (ψ : X → X → ℝ), (∀ v, Continuous (ψ v)) ∧ (∀ v u, 0 ≤ ψ v u) ∧
      (∀ u, ∑ v ∈ N, ψ v u = 1) ∧ ∀ v u, ψ v u ≠ 0 → dist u v < δ := by
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  set N := htf.toFinset
  let φ : X → X → ℝ := fun v u => max 0 (δ - dist u v)
  have hφc : ∀ v, Continuous (φ v) := fun v =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hS : ∀ u, 0 < ∑ v ∈ N, φ v u := by
    intro u
    obtain ⟨v, hv, hd⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ u))
    have hvN : v ∈ N := htf.mem_toFinset.2 hv
    have hpos : 0 < φ v u := lt_max_of_lt_right (by rw [Metric.mem_ball] at hd; linarith)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun w => φ w u) (fun w _ => le_max_left _ _) hvN)
  refine ⟨N, fun v u => φ v u / ∑ w ∈ N, φ w u, fun v => ?_, fun v u => ?_, fun u => ?_,
    fun v u h => ?_⟩
  · exact (hφc v).div (continuous_finsetSum _ fun w _ => hφc w) fun u => (hS u).ne'
  · exact div_nonneg (le_max_left _ _) (hS u).le
  · rw [← Finset.sum_div, div_self (hS u).ne']
  · have : φ v u ≠ 0 := fun h0 => h (by show φ v u / _ = 0; rw [h0, zero_div])
    have h2 : 0 < φ v u := lt_of_le_of_ne (le_max_left _ _) (Ne.symm this)
    by_contra hc
    push Not at hc
    have : φ v u = 0 := max_eq_left (by linarith)
    linarith
theorem measurable_iSup_of_continuous [SecondCountableTopology U] {X : Type*} [MeasurableSpace X]
    (h : X → U → ℝ≥0∞) (hc : ∀ x, Continuous (h x)) (hm : ∀ u, Measurable fun x => h x u) :
    Measurable fun x => ⨆ u, h x u := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense U
  haveI := hDc.to_subtype
  have e : (fun x => ⨆ u, h x u) = fun x => ⨆ d : D, h x d := by
    funext x
    apply le_antisymm
    · refine iSup_le fun u => ?_
      have hcl : IsClosed {u | h x u ≤ ⨆ d : D, h x d} := isClosed_le (hc x) continuous_const
      have hsub : D ⊆ {u | h x u ≤ ⨆ d : D, h x d} := fun d hd =>
        le_iSup (fun d : D => h x d) ⟨d, hd⟩
      exact (hcl.closure_subset_iff.2 hsub) (hDd.closure_eq ▸ Set.mem_univ u)
    · exact iSup_le fun d => le_iSup (fun u => h x u) d
  rw [e]
  exact Measurable.iSup fun d => hm d
theorem exists_approx [TopologicalSpace.MetrizableSpace U] [CompactSpace U] [BorelSpace U]
    {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : unitInterval × U →ᵇ ℝ,
      ∫⁻ t in Set.Ioi 0, ⨆ u, ‖w (t, u) - Real.exp (-t) * g (T t, u)‖ₑ ≤ ENNReal.ofReal ε := by
  letI := TopologicalSpace.metrizableSpaceMetric U
  set Wt : ℝ → ℝ≥0∞ := fun t => ⨆ u, ‖w (t, u)‖ₑ with hWt
  have hWt_fin : ∫⁻ t in Set.Ioi 0, Wt t < ⊤ := by
    simpa [Wt, Real.enorm_eq_ofReal_abs] using hw.2.2
  have hwm : Measurable w := measurable_of_car hw
  choose N ψ hψc hψ0 hψ1 hψd using fun n : ℕ => pou (X := U) (1 / ((n : ℝ) + 1)) (by positivity)
  have hψle : ∀ n v u, v ∈ N n → ψ n v u ≤ 1 := fun n v u hv =>
    (hψ1 n u) ▸ Finset.single_le_sum (fun w _ => hψ0 n w u) hv
  set wn : ℕ → ℝ × U → ℝ := fun n p => ∑ v ∈ N n, ψ n v p.2 * w (p.1, v) with hwn
  set Fn : ℕ → ℝ → ℝ≥0∞ := fun n t => ⨆ u, ‖w (t, u) - wn n (t, u)‖ₑ with hFn
  have hwn_cont : ∀ n t, Continuous fun u => wn n (t, u) := fun n t => by
    show Continuous fun u => ∑ v ∈ N n, ψ n v u * w (t, v)
    exact continuous_finsetSum _ fun v _ => (hψc n v).mul continuous_const
  have hwn_meas : ∀ n u, Measurable fun t => wn n (t, u) := fun n u => by
    show Measurable fun t => ∑ v ∈ N n, ψ n v u * w (t, v)
    exact Finset.measurable_sum _ fun v _ => measurable_const.mul (hw.2.1 v)
  have hFn_meas : ∀ n, Measurable (Fn n) := fun n =>
    measurable_iSup_of_continuous _ (fun t => ((hw.1 t).sub (hwn_cont n t)).enorm)
      (fun u => ((hw.2.1 u).sub (hwn_meas n u)).enorm)
  have hwn_le : ∀ n t u, ‖wn n (t, u)‖ₑ ≤ Wt t := by
    intro n t u
    calc ‖wn n (t, u)‖ₑ ≤ ∑ v ∈ N n, ‖ψ n v u * w (t, v)‖ₑ := enorm_sum_le _ _
      _ = ∑ v ∈ N n, ENNReal.ofReal (ψ n v u) * ‖w (t, v)‖ₑ := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [enorm_mul, Real.enorm_of_nonneg (hψ0 n v u)]
      _ ≤ ∑ v ∈ N n, ENNReal.ofReal (ψ n v u) * Wt t := by
          gcongr with v
          exact le_iSup (fun u' => ‖w (t, u')‖ₑ) v
      _ = ENNReal.ofReal (∑ v ∈ N n, ψ n v u) * Wt t := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun v _ => hψ0 n v u]
      _ = Wt t := by rw [hψ1 n u, ENNReal.ofReal_one, one_mul]
  have hFn_bd : ∀ n t, Fn n t ≤ 2 * Wt t := by
    intro n t
    refine iSup_le fun u => ?_
    calc ‖w (t, u) - wn n (t, u)‖ₑ ≤ ‖w (t, u)‖ₑ + ‖wn n (t, u)‖ₑ := enorm_sub_le
      _ ≤ Wt t + Wt t := add_le_add (le_iSup (fun u' => ‖w (t, u')‖ₑ) u) (hwn_le n t u)
      _ = 2 * Wt t := by rw [two_mul]
  have hFn_lim : ∀ t, Tendsto (fun n => Fn n t) atTop (𝓝 0) := by
    intro t
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    by_cases het : e = ⊤
    · exact Eventually.of_forall fun n => het ▸ le_top
    set δ := e.toReal with hδ
    have hδpos : 0 < δ := ENNReal.toReal_pos he.ne' het
    obtain ⟨η, hη, hηw⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (hw.1 t)) δ hδpos
    obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hη
    filter_upwards [eventually_ge_atTop N0] with n hn
    refine iSup_le fun u => ?_
    have hdiff : w (t, u) - wn n (t, u) = ∑ v ∈ N n, ψ n v u * (w (t, u) - w (t, v)) := by
      simp only [hwn, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hψ1 n u, one_mul]
    have habs : |w (t, u) - wn n (t, u)| ≤ δ := by
      rw [hdiff]
      calc |∑ v ∈ N n, ψ n v u * (w (t, u) - w (t, v))|
          ≤ ∑ v ∈ N n, |ψ n v u * (w (t, u) - w (t, v))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ N n, ψ n v u * δ := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul, abs_of_nonneg (hψ0 n v u)]
            by_cases h0 : ψ n v u = 0
            · rw [h0]; simp
            · refine mul_le_mul_of_nonneg_left ?_ (hψ0 n v u)
              have hd : dist u v < η := by
                have h1 := hψd n v u h0
                have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N0 : ℝ) + 1) := by
                  gcongr
                linarith
              exact (hηw hd).le
        _ = δ := by rw [← Finset.sum_mul, hψ1 n u, one_mul]
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |w (t, u) - wn n (t, u)| ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal habs
      _ = e := ENNReal.ofReal_toReal het
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (fun t => 2 * Wt t) hFn_meas (fun n => ae_of_all _ (hFn_bd n))
    (by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_ne_top (by simp) hWt_fin.ne)
    (ae_of_all _ hFn_lim)
  simp only [lintegral_zero] at hlim
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε2)).exists
  set η : ℝ := ε / (2 * ((N n).card + 1)) with hηdef
  have hηpos : 0 < η := by positivity
  have hcoef : ∀ v : U, ∃ c : unitInterval →ᵇ ℝ,
      ∫⁻ s, ‖wt w (s, v) - c s‖ₑ ≤ ENNReal.ofReal η := by
    intro v
    have hmv : Measurable fun s : unitInterval => wt w (s, v) :=
      (measurable_wt hw).comp (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun s : unitInterval => wt w (s, v)) volume := by
      refine ⟨hmv.aestronglyMeasurable, ?_⟩
      show ∫⁻ s, ‖wt w (s, v)‖ₑ < ⊤
      rw [lintegral_unitInterval _ hmv.enorm]
      calc ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * ‖wt w (T t, v)‖ₑ
          = ∫⁻ t in Set.Ioi 0, ‖w (t, v)‖ₑ :=
            setLIntegral_congr_fun measurableSet_Ioi fun t ht => enorm_wt w ht v
        _ ≤ ∫⁻ t in Set.Ioi 0, Wt t := lintegral_mono fun t => le_iSup (fun u => ‖w (t, u)‖ₑ) v
        _ < ⊤ := hWt_fin
    obtain ⟨c, hc, -⟩ := hint.exists_boundedContinuous_lintegral_sub_le
      (ENNReal.ofReal_pos.2 hηpos).ne'
    exact ⟨c, hc⟩
  choose c hc using hcoef
  let g0 : C(unitInterval × U, ℝ) :=
    ⟨fun p => ∑ v ∈ N n, c v p.1 * ψ n v p.2,
      continuous_finsetSum _ fun v _ =>
        ((c v).continuous.comp continuous_fst).mul ((hψc n v).comp continuous_snd)⟩
  refine ⟨BoundedContinuousFunction.mkOfCompact g0, ?_⟩
  set e : U → ℝ → ℝ≥0∞ := fun v t => ‖w (t, v) - Real.exp (-t) * c v (T t)‖ₑ with he
  have he_meas : ∀ v, Measurable (e v) := fun v =>
    ((hw.2.1 v).sub ((Real.continuous_exp.comp continuous_neg).measurable.mul
      ((c v).continuous.comp continuous_T).measurable)).enorm
  have hpt : ∀ t, ⨆ u, ‖w (t, u) - Real.exp (-t) * BoundedContinuousFunction.mkOfCompact g0 (T t, u)‖ₑ
      ≤ Fn n t + ∑ v ∈ N n, e v t := by
    intro t
    refine iSup_le fun u => ?_
    have hsplit : w (t, u) - Real.exp (-t) * BoundedContinuousFunction.mkOfCompact g0 (T t, u) =
        (w (t, u) - wn n (t, u)) +
          ∑ v ∈ N n, ψ n v u * (w (t, v) - Real.exp (-t) * c v (T t)) := by
      simp only [BoundedContinuousFunction.mkOfCompact_apply, g0, ContinuousMap.coe_mk, hwn,
        Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      have : ∀ v ∈ N n, Real.exp (-t) * (c v (T t) * ψ n v u) =
          ψ n v u * (Real.exp (-t) * c v (T t)) := fun v _ => by ring
      rw [Finset.sum_congr rfl this]
      ring
    rw [hsplit]
    refine (enorm_add_le _ _).trans (add_le_add (le_iSup (fun u' => ‖w (t, u') - wn n (t, u')‖ₑ) u) ?_)
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
    rw [enorm_mul, Real.enorm_of_nonneg (hψ0 n v u)]
    calc ENNReal.ofReal (ψ n v u) * e v t ≤ 1 * e v t := by
          gcongr; exact ENNReal.ofReal_le_one.2 (hψle n v u hv)
      _ = e v t := one_mul _
  have he_int : ∀ v, ∫⁻ t in Set.Ioi 0, e v t ≤ ENNReal.ofReal η := by
    intro v
    have hmc : Measurable fun s : unitInterval => ‖wt w (s, v) - c v s‖ₑ :=
      (((measurable_wt hw).comp (measurable_id.prodMk measurable_const)).sub
        (c v).continuous.measurable).enorm
    calc ∫⁻ t in Set.Ioi 0, e v t
        = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) * ‖wt w (T t, v) - c v (T t)‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          exact (enorm_wt_sub w (fun p => c v p.1) ht v).symm
      _ = ∫⁻ s, ‖wt w (s, v) - c v s‖ₑ := (lintegral_unitInterval _ hmc).symm
      _ ≤ ENNReal.ofReal η := hc v
  calc ∫⁻ t in Set.Ioi 0, ⨆ u, ‖w (t, u) - Real.exp (-t) * BoundedContinuousFunction.mkOfCompact g0 (T t, u)‖ₑ
      ≤ ∫⁻ t in Set.Ioi 0, (Fn n t + ∑ v ∈ N n, e v t) := lintegral_mono hpt
    _ = (∫⁻ t in Set.Ioi 0, Fn n t) + ∑ v ∈ N n, ∫⁻ t in Set.Ioi 0, e v t := by
        rw [lintegral_add_left (hFn_meas n), lintegral_finsetSum _ fun v _ => he_meas v]
    _ ≤ ENNReal.ofReal (ε / 2) + ∑ v ∈ N n, ENNReal.ofReal η :=
        add_le_add hn.le (Finset.sum_le_sum fun v _ => he_int v)
    _ ≤ ENNReal.ofReal ε := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hk : ((N n).card : ℝ) * η ≤ ε / 2 := by
          rw [hηdef]
          have hpos : (0 : ℝ) < 2 * ((N n).card + 1) := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
          nlinarith
        linarith
theorem continuousOn_F [TopologicalSpace.MetrizableSpace U] [CompactSpace U] [BorelSpace U]
    {w : ℝ × U → ℝ} (hw : IsStrongCaratheodory w) :
    ContinuousOn (fun P : ProbabilityMeasure (unitInterval × U) =>
      ∫ p, wt w p ∂(P : Measure (unitInterval × U))) (Set.range youngMeas) := by
  choose g hg using fun n : ℕ => exists_approx hw (1 / ((n : ℝ) + 1)) (by positivity)
  refine TendstoUniformlyOn.continuousOn
    (F := fun n (P : ProbabilityMeasure (unitInterval × U)) => ∫ p, g n p ∂(P : Measure _))
    (p := atTop) ?_ (Eventually.of_forall fun n =>
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g n)).continuousOn).frequently
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop N0] with n hn
  rintro _ ⟨β, rfl⟩
  have hmeas : Measurable fun p => wt w p - g n p :=
    (measurable_wt hw).sub (g n).continuous.measurable
  have h1 : ‖∫ p, wt w p ∂(youngMeas β : Measure (unitInterval × U)) -
      ∫ p, g n p ∂(youngMeas β : Measure (unitInterval × U))‖ₑ ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [← integral_sub (integrable_wt hw β) ((g n).integrable _)]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_enorm_le β _ hmeas).trans ?_)
    refine le_trans (le_of_eq ?_) (hg n)
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => iSup_congr fun u => ?_
    exact enorm_wt_sub w (fun p => g n p) ht u
  rw [dist_eq_norm, ← toReal_enorm]
  calc _ ≤ 1 / ((n : ℝ) + 1) := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    _ ≤ 1 / ((N0 : ℝ) + 1) := by gcongr
    _ < δ := hN0
theorem standardBorel_U [CompactSpace U] [TopologicalSpace.MetrizableSpace U] [BorelSpace U] :
    StandardBorelSpace U := by
  letI := TopologicalSpace.metrizableSpaceMetric U
  haveI : CompleteSpace U := complete_of_compact
  haveI : PolishSpace U := inferInstance
  infer_instance
end Yg
variable [TopologicalSpace U] [CompactSpace U] [TopologicalSpace.MetrizableSpace U]
  [BorelSpace U]
theorem youngMeas_isInducing : Topology.IsInducing (youngMeas (U := U)) := by
  rw [Topology.isInducing_iff]
  apply le_antisymm
  · exact continuous_iff_le_induced.1 Yg.continuous_youngMeas
  · show TopologicalSpace.induced youngMeas _ ≤
      ⨅ w : {w : ℝ × U → ℝ // IsStrongCaratheodory w}, _
    refine le_iInf fun w => ?_
    rw [← continuous_iff_le_induced]
    have key : Continuous[TopologicalSpace.induced (youngMeas (U := U)) inferInstance, inferInstance]
        (fun α : RelaxedControl U => ∫ t in Set.Ioi (0 : ℝ), ∫ u, w.1 (t, u) ∂(α.1 t)) := by
      letI : TopologicalSpace (RelaxedControl U) :=
        TopologicalSpace.induced (youngMeas (U := U)) inferInstance
      have hc : Continuous (youngMeas (U := U)) := continuous_induced_dom
      have := (Yg.continuousOn_F w.2).comp_continuous hc (fun x => ⟨x, rfl⟩)
      convert this using 1
      funext α
      exact Yg.Phi_eq w.2 α
    exact key
theorem range_youngMeas :
    Set.range (youngMeas (U := U)) =
      {P | P.toMeasure.map Prod.fst = (volume : Measure unitInterval)} := by
  ext P
  constructor
  · rintro ⟨β, rfl⟩
    exact Measure.fst_compProd _ _
  · intro hP
    rcases isEmpty_or_nonempty U with hU | hU
    · exfalso
      have h1 := measure_univ (μ := (P : Measure (unitInterval × U)))
      rw [Set.univ_eq_empty_iff.2 inferInstance, measure_empty] at h1
      exact zero_ne_one h1
    · haveI := Yg.standardBorel_U (U := U)
      set ρ : Measure (unitInterval × U) := (P : Measure (unitInterval × U)) with hρ
      have hfst : ρ.fst = volume := hP
      set β : RelaxedControl U := ⟨ρ.condKernel.comap Yg.T Yg.measurable_T, inferInstance⟩ with hβ
      haveI : IsMarkovKernel (youngKernel β) := inferInstance
      refine ⟨β, ?_⟩
      apply Subtype.ext
      show (volume : Measure unitInterval) ⊗ₘ youngKernel β = ρ
      have hpos : ∀ᵐ s : unitInterval ∂(volume : Measure unitInterval), 0 < (s : ℝ) := by
        have h0 : (volume : Measure unitInterval) ({0} : Set unitInterval) = 0 := measure_singleton _
        rw [ae_iff]
        refine measure_mono_null (fun s hs => ?_) h0
        simp only [Set.mem_ofPred_eq, not_lt] at hs
        exact Subtype.ext (le_antisymm hs s.2.1)
      have hae : youngKernel β =ᵐ[volume] ρ.condKernel := by
        filter_upwards [hpos] with s hs
        simp only [youngKernel, hβ, Kernel.comap_apply, Yg.T_negLog s hs]
      rw [Measure.compProd_congr hae, ← hfst]
      exact Measure.disintegrate ρ ρ.condKernel
theorem Yg.isClosed_range_youngMeas : IsClosed (Set.range (youngMeas (U := U))) := by
  let P0 : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have e : Set.range (youngMeas (U := U)) =
      (fun P : ProbabilityMeasure (unitInterval × U) =>
        P.map continuous_fst.measurable.aemeasurable) ⁻¹' {P0} := by
    rw [range_youngMeas]
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map]
    rfl
  rw [e]
  exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)
instance instCompactSpaceRelaxedControl : CompactSpace (RelaxedControl U) := by
  refine ⟨?_⟩
  rw [youngMeas_isInducing.isCompact_iff, Set.image_univ]
  exact Yg.isClosed_range_youngMeas.isCompact
instance instPseudoMetrizableRelaxedControl :
    TopologicalSpace.PseudoMetrizableSpace (RelaxedControl U) :=
  youngMeas_isInducing.pseudoMetrizableSpace
instance instSecondCountableRelaxedControl :
    SecondCountableTopology (RelaxedControl U) :=
  youngMeas_isInducing.secondCountableTopology
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction
namespace BauerleRiederMDP.PDMDP.PD
namespace Yg2
theorem isInducing_testFun (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] :
    IsInducing (fun (μ : ProbabilityMeasure Ω) (f : Ω →ᵇ NNReal) =>
      (∫⁻ ω, f ω ∂(μ : Measure Ω)).toNNReal) := by
  have h1 : IsInducing (ProbabilityMeasure.toFiniteMeasure :
      ProbabilityMeasure Ω → FiniteMeasure Ω) :=
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding Ω).isInducing
  have h2 : IsInducing (FiniteMeasure.toWeakDualBCNN :
      FiniteMeasure Ω → WeakDual NNReal (Ω →ᵇ NNReal)) := ⟨rfl⟩
  have h3 : IsInducing (fun (φ : WeakDual NNReal (Ω →ᵇ NNReal)) (f : Ω →ᵇ NNReal) => φ f) :=
    ⟨rfl⟩
  exact h3.comp (h2.comp h1)
theorem borel_le_giry (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [SecondCountableTopology (ProbabilityMeasure Ω)] :
    borel (ProbabilityMeasure Ω) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure Ω)) := by
  refine MeasurableSpace.generateFrom_le ?_
  intro W hW
  set Φ := fun (μ : ProbabilityMeasure Ω) (f : Ω →ᵇ NNReal) =>
    (∫⁻ ω, f ω ∂(μ : Measure Ω)).toNNReal with hΦdef
  have hΦ : IsInducing Φ := isInducing_testFun Ω
  have hcoord : ∀ f : Ω →ᵇ NNReal, Measurable fun μ : ProbabilityMeasure Ω => Φ μ f := by
    intro f
    have hf : Measurable fun ω => ((f ω : NNReal) : ENNReal) :=
      measurable_coe_nnreal_ennreal.comp f.continuous.measurable
    exact ((Measure.measurable_lintegral hf).comp measurable_subtype_coe).ennreal_toNNReal
  obtain ⟨O, hO, rfl⟩ := hΦ.isOpen_iff.1 hW
  let S : Set (Set (ProbabilityMeasure Ω)) := {B | IsOpen B ∧ MeasurableSet B ∧ B ⊆ Φ ⁻¹' O}
  have hcover : Φ ⁻¹' O = ⋃₀ S := by
    ext μ
    constructor
    · intro hμ
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hO (Φ μ) hμ
      have heq : Φ ⁻¹' ((I : Set (Ω →ᵇ NNReal)).pi u) =
          ⋂ a ∈ I, (fun ν => Φ ν a) ⁻¹' u a := by
        ext ν; simp [Set.mem_pi]
      refine ⟨Φ ⁻¹' ((I : Set (Ω →ᵇ NNReal)).pi u), ⟨?_, ?_, ?_⟩, ?_⟩
      · exact (isOpen_set_pi I.finite_toSet fun a ha => (hu a ha).1).preimage hΦ.continuous
      · rw [heq]
        exact MeasurableSet.biInter I.countable_toSet
          fun a ha => hcoord a (hu a ha).1.measurableSet
      · exact Set.preimage_mono hsub
      · simp only [Set.mem_preimage, Set.mem_pi]
        exact fun a ha => (hu a ha).2
    · rintro ⟨B, hB, hμB⟩
      exact hB.2.2 hμB
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S (fun s hs => hs.1)
  rw [hcover, ← hTU]
  exact MeasurableSet.sUnion hTc (fun s hs => (hTS hs).2.1)
theorem measurable_coe_borel (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] [HasOuterApproxClosed Ω] :
    @Measurable (ProbabilityMeasure Ω) (Measure Ω) (borel _) _
      (fun μ => (μ : Measure Ω)) := by
  letI : MeasurableSpace (ProbabilityMeasure Ω) := borel _
  haveI : OpensMeasurableSpace (ProbabilityMeasure Ω) := ⟨le_rfl⟩
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s | IsOpen s}) (BorelSpace.measurable_eq) isPiSystem_isOpen ?_
  intro G hG
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_le_liminf]
  intro μ
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hG
theorem polish {U : Type*} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace.MetrizableSpace U] : PolishSpace U := by
  letI := TopologicalSpace.metrizableSpaceMetric U
  infer_instance
variable {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [CompactSpace U]
  [TopologicalSpace.MetrizableSpace U] [BorelSpace U]
noncomputable def ruleKernel {S : Type*} [MeasurableSpace S] (f : RelaxedDecisionRule S U) :
    Kernel (S × unitInterval) U :=
  f.1.comap (fun p : S × unitInterval => (-Real.log (p.2 : ℝ), p.1))
    ((measurable_negLog_unitInterval.comp measurable_snd).prodMk measurable_fst)
instance {S : Type*} [MeasurableSpace S] (f : RelaxedDecisionRule S U) :
    IsMarkovKernel (ruleKernel f) := by
  haveI := f.2
  unfold ruleKernel
  infer_instance
theorem sectR_ruleKernel {S : Type*} [MeasurableSpace S] (f : RelaxedDecisionRule S U) (x : S) :
    Kernel.sectR (ruleKernel f) x = youngKernel (f.control x) := by
  ext s : 1
  simp [Kernel.sectR_apply, ruleKernel, youngKernel, RelaxedDecisionRule.control,
    Kernel.comap_apply]
theorem coe_youngMeas_control {S : Type*} [MeasurableSpace S] (f : RelaxedDecisionRule S U)
    (x : S) : (youngMeas (f.control x)).toMeasure =
      (Kernel.const S (volume : Measure unitInterval) ⊗ₖ ruleKernel f) x := by
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply, sectR_ruleKernel]
  rfl
theorem measurable_youngMeas_control {S : Type*} [MeasurableSpace S]
    (f : RelaxedDecisionRule S U) : Measurable fun x => youngMeas (f.control x) := by
  have h := (Kernel.const S (volume : Measure unitInterval) ⊗ₖ ruleKernel f).measurable
  have e : (fun x => (youngMeas (f.control x)).toMeasure) =
      fun x => (Kernel.const S (volume : Measure unitInterval) ⊗ₖ ruleKernel f) x :=
    funext (coe_youngMeas_control f)
  refine (MeasurableEmbedding.subtype_coe ProbabilityMeasure.measurableSet_isProbabilityMeasure).measurable_comp_iff.1 ?_
  change Measurable (fun x => (youngMeas (f.control x)).toMeasure)
  rw [e]
  exact h
end Yg2
open Yg2
variable {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [CompactSpace U]
  [TopologicalSpace.MetrizableSpace U] [BorelSpace U]
theorem measurable_relaxed_control {S : Type*} [MeasurableSpace S] (f : RelaxedDecisionRule S U) :
    @Measurable S (RelaxedControl U) _ (borel (RelaxedControl U)) f.control := by
  have hY := measurable_youngMeas_control f
  refine measurable_generateFrom ?_
  intro V hV
  obtain ⟨W, hW, rfl⟩ := (youngMeas_isInducing (U := U)).isOpen_iff.1 hV
  have hWm : MeasurableSet W :=
    borel_le_giry _ _ (MeasurableSpace.measurableSet_generateFrom hW)
  exact hY hWm
namespace Yg2
theorem g_congr {S : Type*} [TopologicalSpace S] (g : S × RelaxedControl U → EReal)
    (hg : UpperSemicontinuous g) (x : S) {α β : RelaxedControl U}
    (h : youngMeas α = youngMeas β) : g (x, α) = g (x, β) := by
  have key : ∀ α β : RelaxedControl U, youngMeas α = youngMeas β → g (x, α) ≤ g (x, β) := by
    intro α β h
    by_contra hlt
    push Not at hlt
    have hev := hg (x, β) (g (x, α)) hlt
    have hsp : (x, α) ⤳ (x, β) := by
      refine Specializes.prod specializes_rfl ?_
      rw [← (youngMeas_isInducing (U := U)).specializes_iff, h]
    have := hev.filter_mono (specializes_iff_pure.1 hsp)
    exact lt_irrefl _ (Filter.eventually_pure.1 this)
  exact le_antisymm (key α β h) (key β α h.symm)
end Yg2
theorem relaxed_selection [Nonempty U] {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (g : S × RelaxedControl U → EReal) (hg : UpperSemicontinuous g) :
    ∃ f : RelaxedDecisionRule S U, ∀ x, g (x, f.control x) = ⨆ α, g (x, α) := by
  haveI : PolishSpace U := polish
  obtain ⟨u0⟩ := ‹Nonempty U›
  let K : Set (ProbabilityMeasure (unitInterval × U)) := Set.range youngMeas
  have hKc : IsCompact K := isCompact_range (youngMeas_isInducing (U := U)).continuous
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  haveI : Nonempty K :=
    ⟨⟨youngMeas ⟨Kernel.const ℝ (Measure.dirac u0), inferInstance⟩, Set.mem_range_self _⟩⟩
  letI mK : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  let sec : K → RelaxedControl U := fun P => P.2.choose
  have hsec : ∀ P : K, youngMeas (sec P) = P := fun P => P.2.choose_spec
  let g' : S × K → EReal := fun q => g (q.1, sec q.2)
  have hg' : UpperSemicontinuous g' := by
    intro q c hc
    have h1 := hg (q.1, sec q.2) c hc
    have ht : Tendsto (fun q' : S × K => (q'.1, sec q'.2)) (𝓝 q) (𝓝 (q.1, sec q.2)) := by
      rw [nhds_prod_eq (x := q.1) (y := sec q.2), (youngMeas_isInducing (U := U)).nhds_eq_comap]
      refine (continuous_fst.tendsto q).prodMk ?_
      rw [tendsto_comap_iff, hsec q.2]
      have : (youngMeas ∘ fun q' : S × K => sec q'.2) = fun q' => (q'.2 : ProbabilityMeasure _) :=
        funext fun q' => hsec q'.2
      rw [this]
      exact (continuous_subtype_val.comp continuous_snd).tendsto q
    exact ht.eventually h1
  obtain ⟨Pst, hPm, hPst⟩ := exists_measurable_argmax g' hg'
  have hPmeas : Measurable fun x => (Pst x : ProbabilityMeasure (unitInterval × U)).toMeasure :=
    (measurable_coe_borel (unitInterval × U)).comp
      ((continuous_subtype_val.borel_measurable).comp hPm)
  let η : Kernel S (unitInterval × U) :=
    { toFun := fun x => (Pst x : ProbabilityMeasure (unitInterval × U)).toMeasure
      measurable' := hPmeas }
  haveI : IsMarkovKernel η := ⟨fun x => by
    show IsProbabilityMeasure (Pst x : ProbabilityMeasure (unitInterval × U)).toMeasure
    infer_instance⟩
  let ξ : Kernel (S × unitInterval) U := Kernel.condKernel η
  have hdis : Kernel.fst η ⊗ₖ ξ = η := Kernel.IsCondKernel.disintegrate
  have hfst : ∀ x, Kernel.fst η x = volume := by
    intro x
    rw [Kernel.fst_apply]
    obtain ⟨α, hα⟩ := (Pst x).2
    show (Pst x : ProbabilityMeasure (unitInterval × U)).toMeasure.map Prod.fst = volume
    rw [← hα]
    exact Measure.fst_compProd _ _
  have hηx : ∀ x, η x = (volume : Measure unitInterval) ⊗ₘ Kernel.sectR ξ x := by
    intro x
    conv_lhs => rw [← hdis]
    rw [Kernel.compProd_apply_eq_compProd_sectR, hfst]
  let e : ℝ → unitInterval := fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-t))
  have he : Measurable e :=
    (continuous_projIcc.comp (Real.continuous_exp.comp continuous_neg)).measurable
  let fr : RelaxedDecisionRule S U :=
    ⟨ξ.comap (fun p : ℝ × S => (p.2, e p.1)) (measurable_snd.prodMk (he.comp measurable_fst)),
      inferInstance⟩
  have hyk : ∀ x, youngKernel (fr.control x) =ᵐ[volume] Kernel.sectR ξ x := by
    intro x
    have h0 : ∀ᵐ s : unitInterval ∂volume, s ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact measure_singleton 0
    filter_upwards [h0] with s hs
    have hs' : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne s.2.1 (fun h => hs (Subtype.ext h.symm))
    have hes : e (-Real.log (s : ℝ)) = s := by
      apply Subtype.ext
      simp only [e, neg_neg, Real.exp_log hs']
      rw [Set.projIcc_of_mem _ s.2]
    simp [youngKernel, RelaxedDecisionRule.control, fr, Kernel.comap_apply, Kernel.sectR_apply,
      hes]
  have hfr : ∀ x, youngMeas (fr.control x) = (Pst x : ProbabilityMeasure _) := by
    intro x
    apply Subtype.ext
    show (volume : Measure unitInterval) ⊗ₘ youngKernel (fr.control x) = η x
    rw [hηx, Measure.compProd_congr (hyk x)]
  refine ⟨fr, fun x => ?_⟩
  have h1 : g (x, fr.control x) = g' (x, Pst x) := by
    show g (x, fr.control x) = g (x, sec (Pst x))
    exact g_congr g hg x ((hfr x).trans (hsec (Pst x)).symm)
  rw [h1, hPst x]
  apply le_antisymm
  · exact iSup_le fun P => le_iSup (fun α => g (x, α)) (sec P)
  · refine iSup_le fun α => ?_
    have : g (x, α) = g' (x, ⟨youngMeas α, Set.mem_range_self _⟩) := by
      show g (x, α) = g (x, sec ⟨youngMeas α, Set.mem_range_self _⟩)
      exact g_congr g hg x (hsec ⟨youngMeas α, Set.mem_range_self _⟩).symm
    rw [this]
    exact le_iSup (fun P : K => g' (x, P)) _
theorem measurable_flow_relaxedRule_core {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (M : JumpModel E U) (b : E → ℝ)
    (hcc : M.ContinuityCompactness b) (f : RelaxedDecisionRule E U) :
    Measurable fun p : E × ℝ => M.flow (f.control p.1) p.1 p.2 := by
  letI mR : MeasurableSpace (RelaxedControl U) := borel _
  haveI : BorelSpace (RelaxedControl U) := ⟨rfl⟩
  have hc : Measurable f.control := measurable_relaxed_control f
  have hH : Continuous fun q : ℝ × E × RelaxedControl U => M.flow q.2.2 q.2.1 (max q.1 0) := by
    have := hcc.flow_continuous
    exact this.comp_continuous
      (by fun_prop : Continuous fun q : ℝ × E × RelaxedControl U => (max q.1 0, q.2.1, q.2.2))
      (fun q => show (0 : ℝ) ≤ max q.1 0 from le_max_right _ _)
  have hmeas : Measurable fun p : E × ℝ => (p.2, p.1, f.control p.1) :=
    measurable_snd.prodMk (measurable_fst.prodMk (hc.comp measurable_fst))
  have := hH.measurable.comp hmeas
  convert this using 1
  funext p
  rcases le_total 0 p.2 with h | h
  · simp [max_eq_left h]
  · simp [max_eq_right h, M.flow_nonpos _ _ _ h, M.flow_nonpos _ _ 0 le_rfl]
end BauerleRiederMDP.PDMDP.PD


open MeasureTheory ProbabilityTheory Filter Topology
open BauerleRiederMDP.PDMDP
open MDPFinance.PDMDP (erealIntegral IBbPlus)

theorem solution {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace.MetrizableSpace U] [BorelSpace U] {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (M : JumpModel E U) (b : E → ℝ)
    (hcc : M.ContinuityCompactness b) (f : RelaxedDecisionRule E U) :
    Measurable fun p : E × ℝ => M.flow (f.control p.1) p.1 p.2 := by
  apply BauerleRiederMDP.PDMDP.PD.measurable_flow_relaxedRule_core <;> assumption
