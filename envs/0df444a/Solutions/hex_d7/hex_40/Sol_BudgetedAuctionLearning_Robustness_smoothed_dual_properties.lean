-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.smoothed_dual_properties
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:45:50.262481+00:00
-- url     : https://prove2.me/submissions/15b77159-98ef-4dc5-9d5a-1031833bc0be

import Mathlib
import Definitions.hex_8f.hex_33.Def_BudgetedAuctionLearning_Robustness_DualPotential
import Theorems.hex_7b.hex_3d.Thm_BudgetedAuctionLearning_Robustness_dual_threshold_monotone
import Theorems.hex_ba.hex_d0.Thm_BudgetedAuctionLearning_Robustness_dual_threshold_at_zero
import Theorems.hex_2a.hex_e1.Thm_BudgetedAuctionLearning_Robustness_shifted_dual_bound

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.C

/-! Basic measurability and bounds. -/

lemma meas_vL : Measurable (fun v : ValuePair => (v.1 : ℝ)) :=
  measurable_subtype_coe.comp measurable_fst

lemma meas_vO : Measurable (fun v : ValuePair => (v.2 : ℝ)) :=
  measurable_subtype_coe.comp measurable_snd

lemma meas_roundValue : Measurable (fun p : ℝ≥0 × ValuePair => roundValue p.1 p.2) := by
  unfold roundValue
  refine (meas_vO.comp measurable_snd).mul (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)

lemma meas_roundPayO (fmt : AuctionFormat) :
    Measurable (fun p : ℝ≥0 × ValuePair => roundPayO fmt p.1 p.2) := by
  unfold roundPayO auctionPayO
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)
  · cases fmt
    · exact measurable_coe_nnreal_real.comp measurable_fst
    · exact meas_vL.comp measurable_snd

lemma meas_roundPayL (fmt : AuctionFormat) :
    Measurable (fun p : ℝ≥0 × ValuePair => roundPayL fmt p.1 p.2) := by
  unfold roundPayL auctionPayL
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)
  · cases fmt
    · exact meas_vL.comp measurable_snd
    · exact measurable_coe_nnreal_real.comp measurable_fst

lemma meas_fv (a : FakeValue) : Measurable (fun v : ValuePair => (a.toFun v.2, v)) :=
  (a.measurable_toFun.comp measurable_snd).prodMk measurable_id

lemma roundValue_nonneg (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundValue b v := by
  unfold roundValue
  exact mul_nonneg v.2.2.1 (by split_ifs <;> norm_num)

lemma roundValue_le (b : ℝ≥0) (v : ValuePair) : roundValue b v ≤ (v.2 : ℝ) := by
  unfold roundValue
  have h0 := v.2.2.1
  split_ifs <;> simp [h0]

lemma roundValue_le_one (b : ℝ≥0) (v : ValuePair) : roundValue b v ≤ 1 :=
  (roundValue_le b v).trans v.2.2.2

lemma roundPayO_nonneg (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundPayO fmt b v := by
  unfold roundPayO auctionPayO
  split_ifs
  · cases fmt
    · exact b.2
    · exact v.1.2.1
  · exact le_rfl

lemma roundPayO_le (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) {M : ℝ} (hM : 1 ≤ M)
    (hb : (b : ℝ) ≤ M) : roundPayO fmt b v ≤ M := by
  unfold roundPayO auctionPayO
  split_ifs
  · cases fmt
    · exact hb
    · exact v.1.2.2.trans hM
  · linarith

lemma roundPayL_nonneg (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundPayL fmt b v := by
  unfold roundPayL auctionPayL
  split_ifs
  · exact le_rfl
  · cases fmt
    · exact v.1.2.1
    · exact b.2

lemma roundPayL_le_one (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : roundPayL fmt b v ≤ 1 := by
  unfold roundPayL auctionPayL
  split_ifs with h
  · exact zero_le_one
  · cases fmt
    · exact v.1.2.2
    · exact (not_lt.mp h).trans v.1.2.2

/-! Real-valued expectations. -/

noncomputable def U (D : Measure ValuePair) (a : FakeValue) : ℝ := ∫ v, roundValue (a.toFun v.2) v ∂D
noncomputable def Q (fmt : AuctionFormat) (D : Measure ValuePair) (a : FakeValue) : ℝ :=
  ∫ v, roundPayO fmt (a.toFun v.2) v ∂D
noncomputable def P (fmt : AuctionFormat) (D : Measure ValuePair) (a : FakeValue) : ℝ :=
  ∫ v, roundPayL fmt (a.toFun v.2) v ∂D

def Bdd (M : ℝ) (a : FakeValue) : Prop := ∀ x, ((a.toFun x : ℝ≥0) : ℝ) ≤ M

variable (D : Measure ValuePair) [IsProbabilityMeasure D]

lemma int_bdd {f : ValuePair → ℝ} (hf : Measurable f) {M : ℝ} (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ M) :
    Integrable f D :=
  Integrable.of_bound (C := M) hf.aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]; exact h1 v)

lemma int_U (a : FakeValue) : Integrable (fun v => roundValue (a.toFun v.2) v) D :=
  int_bdd D (meas_roundValue.comp (meas_fv a)) (fun v => roundValue_nonneg _ _)
    (fun v => roundValue_le_one _ _)

lemma int_Q (fmt : AuctionFormat) {a : FakeValue} {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) :
    Integrable (fun v => roundPayO fmt (a.toFun v.2) v) D :=
  int_bdd D ((meas_roundPayO fmt).comp (meas_fv a)) (fun v => roundPayO_nonneg _ _ _)
    (fun v => roundPayO_le _ _ _ hM (ha _))

lemma int_P (fmt : AuctionFormat) (a : FakeValue) :
    Integrable (fun v => roundPayL fmt (a.toFun v.2) v) D :=
  int_bdd D ((meas_roundPayL fmt).comp (meas_fv a)) (fun v => roundPayL_nonneg _ _ _)
    (fun v => roundPayL_le_one _ _ _)

lemma int_vO : Integrable (fun v : ValuePair => (v.2 : ℝ)) D :=
  int_bdd D meas_vO (fun v => v.2.2.1) (fun v => v.2.2.2)

lemma int_vL : Integrable (fun v : ValuePair => (v.1 : ℝ)) D :=
  int_bdd D meas_vL (fun v => v.1.2.1) (fun v => v.1.2.2)

lemma expValue_eq (a : FakeValue) : expValue D a = ENNReal.ofReal (U D a) := by
  unfold expValue U
  rw [ofReal_integral_eq_lintegral_ofReal (int_U D a)
    (Eventually.of_forall fun v => roundValue_nonneg _ _)]

lemma expPayO_eq (fmt : AuctionFormat) {a : FakeValue} {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) :
    expPayO fmt D a = ENNReal.ofReal (Q fmt D a) := by
  unfold expPayO Q
  rw [ofReal_integral_eq_lintegral_ofReal (int_Q D fmt hM ha)
    (Eventually.of_forall fun v => roundPayO_nonneg _ _ _)]

lemma expPayL_eq (fmt : AuctionFormat) (a : FakeValue) : expPayL fmt D a = ENNReal.ofReal (P fmt D a) := by
  unfold expPayL P
  rw [ofReal_integral_eq_lintegral_ofReal (int_P D fmt a)
    (Eventually.of_forall fun v => roundPayL_nonneg _ _ _)]

omit [IsProbabilityMeasure D] in
lemma U_nonneg (a : FakeValue) : 0 ≤ U D a := integral_nonneg fun _ => roundValue_nonneg _ _
omit [IsProbabilityMeasure D] in
lemma Q_nonneg (fmt : AuctionFormat) (a : FakeValue) : 0 ≤ Q fmt D a :=
  integral_nonneg fun _ => roundPayO_nonneg _ _ _
omit [IsProbabilityMeasure D] in
lemma P_nonneg (fmt : AuctionFormat) (a : FakeValue) : 0 ≤ P fmt D a :=
  integral_nonneg fun _ => roundPayL_nonneg _ _ _

omit [IsProbabilityMeasure D] in
lemma meanO_nonneg : 0 ≤ meanOptimizerValue D := integral_nonneg fun v => v.2.2.1

lemma expPayL_toReal (fmt : AuctionFormat) (a : FakeValue) : (expPayL fmt D a).toReal = P fmt D a := by
  rw [expPayL_eq, ENNReal.toReal_ofReal (P_nonneg D fmt a)]

/-! Truncation of fake values. -/

noncomputable def trunc (M : ℝ≥0) (a : FakeValue) : FakeValue :=
  ⟨fun x => min (a.toFun x) M, a.measurable_toFun.min measurable_const⟩

lemma bdd_trunc (M : ℝ≥0) (a : FakeValue) : Bdd M (trunc M a) := fun x => by
  show ((min (a.toFun x) M : ℝ≥0) : ℝ) ≤ M
  exact_mod_cast min_le_right _ _

lemma vL_lt_min {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    ((v.1 : ℝ) < ((min b M : ℝ≥0) : ℝ)) ↔ (v.1 : ℝ) < (b : ℝ) := by
  rw [NNReal.coe_min, lt_min_iff]
  exact and_iff_left (v.1.2.2.trans_lt hM)

lemma roundValue_min {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundValue (min b M) v = roundValue b v := by
  unfold roundValue
  simp only [vL_lt_min hM]

lemma roundPayL_min (fmt : AuctionFormat) {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundPayL fmt (min b M) v = roundPayL fmt b v := by
  unfold roundPayL auctionPayL
  by_cases h : (v.1 : ℝ) < (b : ℝ)
  · rw [if_pos h, if_pos ((vL_lt_min hM v).2 h)]
  · rw [if_neg h, if_neg (mt (vL_lt_min hM v).1 h)]
    have : min b M = b := by
      refine min_eq_left ?_
      have : (b : ℝ) ≤ M := (not_lt.mp h).trans (v.1.2.2.trans hM.le)
      exact_mod_cast this
    rw [this]

lemma roundPayO_min_le (fmt : AuctionFormat) {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundPayO fmt (min b M) v ≤ roundPayO fmt b v := by
  unfold roundPayO auctionPayO
  by_cases h : (v.1 : ℝ) < (b : ℝ)
  · rw [if_pos h, if_pos ((vL_lt_min hM v).2 h)]
    cases fmt
    · exact_mod_cast min_le_left b M
    · exact le_rfl
  · rw [if_neg h, if_neg (mt (vL_lt_min hM v).1 h)]

lemma expValue_trunc {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expValue D (trunc M a) = expValue D a := by
  unfold expValue
  refine lintegral_congr fun v => ?_
  exact congrArg _ (roundValue_min hM v)

lemma expPayL_trunc (fmt : AuctionFormat) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expPayL fmt D (trunc M a) = expPayL fmt D a := by
  unfold expPayL
  refine lintegral_congr fun v => ?_
  exact congrArg _ (roundPayL_min fmt hM v)

omit [IsProbabilityMeasure D] in
lemma expPayO_trunc_le (fmt : AuctionFormat) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expPayO fmt D (trunc M a) ≤ expPayO fmt D a := by
  unfold expPayO
  refine lintegral_mono fun v => ?_
  exact ENNReal.ofReal_le_ofReal (roundPayO_min_le fmt hM v)

/-! The dual function. -/

noncomputable def obj (fmt : AuctionFormat) (D : Measure ValuePair) (ρL μ lam g : ℝ) (a : FakeValue) : ℝ :=
  U D a - μ * lam * Q fmt D a + g * (ρL - lam * P fmt D a)

noncomputable def term (fmt : AuctionFormat) (D : Measure ValuePair) (ρL μ lam g : ℝ) (a : FakeValue) : EReal :=
  (((expValue D a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * expPayO fmt D a : ℝ≥0∞) : EReal)) +
      ((g * (ρL - lam * (expPayL fmt D a).toReal) : ℝ) : EReal)

omit [IsProbabilityMeasure D] in
lemma dual_def (fmt : AuctionFormat) (ρL μ lam g : ℝ) :
    dualFunction fmt D ρL μ lam g = ⨆ a, term fmt D ρL μ lam g a := rfl

lemma term_eq (fmt : AuctionFormat) (ρL μ lam g : ℝ) (hμl : 0 ≤ μ * lam) {a : FakeValue} {M : ℝ}
    (hM : 1 ≤ M) (ha : Bdd M a) :
    term fmt D ρL μ lam g a = ((obj fmt D ρL μ lam g a : ℝ) : EReal) := by
  unfold term obj
  rw [expValue_eq, expPayO_eq D fmt hM ha, expPayL_toReal, ← ENNReal.ofReal_mul hμl,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left (U_nonneg D a),
    max_eq_left (mul_nonneg hμl (Q_nonneg D fmt a)), ← EReal.coe_sub, ← EReal.coe_add]

lemma term_le_trunc (fmt : AuctionFormat) (ρL μ lam g : ℝ) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    term fmt D ρL μ lam g a ≤ term fmt D ρL μ lam g (trunc M a) := by
  unfold term
  rw [expValue_trunc D hM, expPayL_trunc D fmt hM]
  refine add_le_add (EReal.sub_le_sub le_rfl ?_) le_rfl
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2
    (mul_le_mul le_rfl (expPayO_trunc_le D fmt hM a) zero_le zero_le)

lemma dual_le (fmt : AuctionFormat) (ρL μ lam g : ℝ) (hμl : 0 ≤ μ * lam) {M : ℝ} (hM : 1 < M)
    (c : EReal) :
    dualFunction fmt D ρL μ lam g ≤ c ↔
      ∀ a, Bdd M a → ((obj fmt D ρL μ lam g a : ℝ) : EReal) ≤ c := by
  rw [dual_def]
  constructor
  · intro h a ha
    rw [← term_eq D fmt ρL μ lam g hμl hM.le ha]
    exact (le_iSup (term fmt D ρL μ lam g) a).trans h
  · intro h
    refine iSup_le fun a => ?_
    have hM' : (1 : ℝ) < (M.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal M (by linarith)]; exact hM
    have hb : Bdd M (trunc M.toNNReal a) := by
      have := bdd_trunc M.toNNReal a
      rwa [Real.coe_toNNReal M (by linarith)] at this
    refine (term_le_trunc D fmt ρL μ lam g hM' a).trans ?_
    rw [term_eq D fmt ρL μ lam g hμl hM.le hb]
    exact h _ hb

/-! Randomized fake values. -/

lemma meas_ofReal_value (v : ValuePair) : Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundValue b v)) :=
  (meas_roundValue.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
lemma meas_ofReal_payO (fmt : AuctionFormat) (v : ValuePair) :
    Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundPayO fmt b v)) :=
  ((meas_roundPayO fmt).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
lemma meas_ofReal_payL (fmt : AuctionFormat) (v : ValuePair) :
    Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundPayL fmt b v)) :=
  ((meas_roundPayL fmt).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal

noncomputable def mixK (t : ℝ) (a b : FakeValue) : Kernel I ℝ≥0 where
  toFun x := ENNReal.ofReal t • Measure.dirac (a.toFun x) + ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp a.measurable_toFun)).const_mul _).add
      (((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp b.measurable_toFun)).const_mul _)

noncomputable def mixV (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : FakeValue) : RandomizedFakeValue :=
  ⟨mixK t a b, ⟨fun x => ⟨by
    show (ENNReal.ofReal t • Measure.dirac (a.toFun x) +
      ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun x)) Set.univ = 1
    simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ht0 (by linarith)]
    simp⟩⟩⟩

lemma lint_mix (t : ℝ) (a b : FakeValue) (f : ℝ≥0 → ValuePair → ℝ≥0∞)
    (hf : ∀ v, Measurable (fun c => f c v))
    (ha : Measurable (fun v : ValuePair => f (a.toFun v.2) v)) :
    ∫⁻ v, ∫⁻ c, f c v ∂(mixK t a b v.2) ∂D =
      ENNReal.ofReal t * (∫⁻ v, f (a.toFun v.2) v ∂D) +
        ENNReal.ofReal (1 - t) * (∫⁻ v, f (b.toFun v.2) v ∂D) := by
  have h : ∀ v : ValuePair, ∫⁻ c, f c v ∂(mixK t a b v.2) =
      ENNReal.ofReal t * f (a.toFun v.2) v + ENNReal.ofReal (1 - t) * f (b.toFun v.2) v := by
    intro v
    show ∫⁻ c, f c v ∂(ENNReal.ofReal t • Measure.dirac (a.toFun v.2) +
      ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun v.2)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hf v), lintegral_dirac' _ (hf v)]
    rfl
  simp only [h]
  rw [lintegral_add_left (ha.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma rand_mix (fmt : AuctionFormat) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : FakeValue) {M : ℝ}
    (hM : 1 ≤ M) (ha : Bdd M a) (hb : Bdd M b) :
    randValue D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * U D a + (1 - t) * U D b) ∧
    randPayO fmt D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * Q fmt D a + (1 - t) * Q fmt D b) ∧
    randPayL fmt D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * P fmt D a + (1 - t) * P fmt D b) := by
  have ht' : 0 ≤ 1 - t := by linarith
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal t * ENNReal.ofReal x + ENNReal.ofReal (1 - t) * ENNReal.ofReal y =
        ENNReal.ofReal (t * x + (1 - t) * y) := by
    intro x y hx hy
    rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul ht',
      ← ENNReal.ofReal_add (mul_nonneg ht0 hx) (mul_nonneg ht' hy)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← key _ _ (U_nonneg D a) (U_nonneg D b), ← expValue_eq, ← expValue_eq]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundValue c v)) meas_ofReal_value
      (meas_roundValue.comp (meas_fv a)).ennreal_ofReal
  · rw [← key _ _ (Q_nonneg D fmt a) (Q_nonneg D fmt b), ← expPayO_eq D fmt hM ha,
      ← expPayO_eq D fmt hM hb]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundPayO fmt c v)) (meas_ofReal_payO fmt)
      ((meas_roundPayO fmt).comp (meas_fv a)).ennreal_ofReal
  · rw [← key _ _ (P_nonneg D fmt a) (P_nonneg D fmt b), ← expPayL_eq, ← expPayL_eq]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundPayL fmt c v)) (meas_ofReal_payL fmt)
      ((meas_roundPayL fmt).comp (meas_fv a)).ennreal_ofReal

/-! The Lagrangian benchmark. -/

lemma lint_vO : ∫⁻ v, ENNReal.ofReal (v.2 : ℝ) ∂D = ENNReal.ofReal (meanOptimizerValue D) := by
  unfold meanOptimizerValue
  rw [ofReal_integral_eq_lintegral_ofReal (int_vO D) (Eventually.of_forall fun v => v.2.2.1)]

lemma randValue_le (V : RandomizedFakeValue) : randValue D V ≤ ENNReal.ofReal (meanOptimizerValue D) := by
  rw [← lint_vO]
  refine lintegral_mono fun v => ?_
  have := V.isMarkov
  calc ∫⁻ b, ENNReal.ofReal (roundValue b v) ∂(V.kernel v.2)
      ≤ ∫⁻ _, ENNReal.ofReal (v.2 : ℝ) ∂(V.kernel v.2) :=
        lintegral_mono fun b => ENNReal.ofReal_le_ofReal (roundValue_le _ _)
    _ = ENNReal.ofReal (v.2 : ℝ) := by simp

lemma bench_le (fmt : AuctionFormat) (ρL μ : ℝ) :
    lagrangianBenchmark fmt D ρL μ ≤ ((meanOptimizerValue D : ℝ) : EReal) := by
  unfold lagrangianBenchmark
  refine iSup_le fun V => iSup_le fun lam => iSup_le fun _ => ?_
  calc ((randValue D V : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * randPayO fmt D V : ℝ≥0∞) : EReal)
      ≤ ((randValue D V : ℝ≥0∞) : EReal) - 0 :=
        EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)
    _ = ((randValue D V : ℝ≥0∞) : EReal) := sub_zero _
    _ ≤ ((ENNReal.ofReal (meanOptimizerValue D) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (randValue_le D V)
    _ = ((meanOptimizerValue D : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (meanO_nonneg D)]

omit [IsProbabilityMeasure D] in
lemma le_bench (fmt : AuctionFormat) (ρL μ : ℝ) (V : RandomizedFakeValue) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ENNReal.ofReal ρL ≤ ENNReal.ofReal lam * randPayL fmt D V) :
    ((randValue D V : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * randPayO fmt D V : ℝ≥0∞) : EReal)
      ≤ lagrangianBenchmark fmt D ρL μ :=
  le_iSup_of_le V (le_iSup_of_le lam (le_iSup_of_le (show _ ∧ _ from ⟨hl, h⟩) le_rfl))

/-- Two-point mixtures of bounded fake values are admissible in program (5). -/
lemma le_bench_mix (fmt : AuctionFormat) (ρL μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a b : FakeValue) {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) (hb : Bdd M b) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ρL ≤ lam * (t * P fmt D a + (1 - t) * P fmt D b)) :
    ((t * (U D a - μ * lam * Q fmt D a) + (1 - t) * (U D b - μ * lam * Q fmt D b) : ℝ) : EReal)
      ≤ lagrangianBenchmark fmt D ρL μ := by
  have ht' : 0 ≤ 1 - t := by linarith
  obtain ⟨h1, h2, h3⟩ := rand_mix D fmt t ht0 ht1 a b hM ha hb
  have := le_bench D fmt ρL μ (mixV t ht0 ht1 a b) lam hl (by
    rw [h3, ← ENNReal.ofReal_mul hl]; exact ENNReal.ofReal_le_ofReal h)
  have hQ : 0 ≤ t * Q fmt D a + (1 - t) * Q fmt D b :=
    add_nonneg (mul_nonneg ht0 (Q_nonneg D fmt a)) (mul_nonneg ht' (Q_nonneg D fmt b))
  have hU : 0 ≤ t * U D a + (1 - t) * U D b :=
    add_nonneg (mul_nonneg ht0 (U_nonneg D a)) (mul_nonneg ht' (U_nonneg D b))
  rw [h1, h2, ← ENNReal.ofReal_mul (mul_nonneg hμ hl), EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal, max_eq_left hU,
    max_eq_left (mul_nonneg (mul_nonneg hμ hl) hQ), ← EReal.coe_sub] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

lemma le_bench_det (fmt : AuctionFormat) (ρL μ : ℝ) (hμ : 0 ≤ μ)
    (a : FakeValue) {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ρL ≤ lam * P fmt D a) :
    ((U D a - μ * lam * Q fmt D a : ℝ) : EReal) ≤ lagrangianBenchmark fmt D ρL μ := by
  have := le_bench_mix D fmt ρL μ hμ 1 zero_le_one le_rfl a a hM ha ha lam hl (by simpa using h)
  simpa using this

/-! A one-constraint Lagrange duality lemma for two-point mixtures. -/

/-! The small constant bid. -/

noncomputable def cst (b : ℝ≥0) : FakeValue := ⟨fun _ => b, measurable_const⟩

lemma bdd_cst (b : ℝ≥0) (M : ℝ) (h : (b : ℝ) ≤ M) : Bdd M (cst b) := fun _ => h

noncomputable def mass (δ : ℝ) : ℝ := D.real {v : ValuePair | δ ≤ (v.1 : ℝ)}

lemma ms_ge (δ : ℝ) : MeasurableSet {v : ValuePair | δ ≤ (v.1 : ℝ)} :=
  measurableSet_le measurable_const meas_vL

lemma exists_mass (hEL : 0 < meanLearnerValue D) : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧ 0 < mass D δ0 := by
  by_contra hc
  push Not at hc
  have hz : ∀ n : ℕ, D {v : ValuePair | (1 : ℝ) / (n + 1) ≤ (v.1 : ℝ)} = 0 := by
    intro n
    have := hc (1 / (n + 1)) (by positivity) (by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have h0 : mass D (1 / (n + 1)) = 0 := le_antisymm this measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h0
  have hpos : D {v : ValuePair | 0 < (v.1 : ℝ)} = 0 := by
    have : {v : ValuePair | 0 < (v.1 : ℝ)} ⊆ ⋃ n : ℕ, {v : ValuePair | (1 : ℝ) / (n + 1) ≤ (v.1 : ℝ)} := by
      intro v hv
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hv
      exact Set.mem_iUnion.2 ⟨n, hn.le⟩
    exact measure_mono_null this (measure_iUnion_null hz)
  have : (fun v : ValuePair => (v.1 : ℝ)) =ᵐ[D] 0 := by
    refine measure_mono_null (fun v hv => ?_) hpos
    exact lt_of_le_of_ne v.1.2.1 (Ne.symm hv)
  have h0 : meanLearnerValue D = 0 := by
    unfold meanLearnerValue
    rw [integral_congr_ae this]; simp
  linarith

lemma mass_anti {δ δ' : ℝ} (h : δ ≤ δ') : mass D δ' ≤ mass D δ :=
  measureReal_mono fun _ hv => le_trans h hv

lemma P_cst_ge (fmt : AuctionFormat) (δ : ℝ≥0) :
    ∫ v in {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)},
        (match fmt with | .firstPrice => (v.1 : ℝ) | .secondPrice => (δ : ℝ)) ∂D ≤ P fmt D (cst δ) := by
  rw [← integral_indicator (ms_ge _)]
  refine integral_mono (Integrable.indicator ?_ (ms_ge _)) (int_P D fmt _) (fun v => ?_)
  · cases fmt
    · exact int_vL D
    · exact integrable_const _
  · by_cases h : (δ : ℝ) ≤ (v.1 : ℝ)
    · rw [Set.indicator_of_mem (show v ∈ {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)} from h)]
      have h' : ¬ (v.1 : ℝ) < (δ : ℝ) := not_lt.mpr h
      cases fmt <;> simp [roundPayL, auctionPayL, cst, h']
    · rw [Set.indicator_of_notMem (show v ∉ {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)} from h)]
      exact roundPayL_nonneg _ _ _

lemma setInt_const (δ c : ℝ) :
    ∫ _ in {v : ValuePair | δ ≤ (v.1 : ℝ)}, c ∂D = mass D δ * c := by
  rw [setIntegral_const, smul_eq_mul]; rfl

lemma P_cst_ge_mass (fmt : AuctionFormat) (δ : ℝ≥0) : (δ : ℝ) * mass D δ ≤ P fmt D (cst δ) := by
  refine le_trans ?_ (P_cst_ge D fmt δ)
  rw [mul_comm, ← setInt_const]
  refine setIntegral_mono_on (integrable_const _).integrableOn ?_ (ms_ge _) (fun v hv => ?_)
  · cases fmt
    · exact (int_vL D).integrableOn
    · exact (integrable_const _).integrableOn
  · cases fmt
    · exact hv
    · exact le_rfl

lemma tendsto_mid : Tendsto (fun n : ℕ => D.real {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)})
    atTop (𝓝 0) := by
  let s : ℕ → Set ValuePair := fun n => {v | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)}
  have hs : ∀ n, MeasurableSet (s n) := fun n =>
    (measurableSet_lt measurable_const meas_vL).inter (measurableSet_lt meas_vL measurable_const)
  have hanti : Antitone s := by
    intro m n hmn v hv
    refine ⟨hv.1, hv.2.trans_le ?_⟩
    exact Nat.one_div_le_one_div hmn
  have hempty : (⋂ n, s n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv => ?_
    have h0 := (Set.mem_iInter.1 hv 0).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) h0
    exact lt_asymm hn (Set.mem_iInter.1 hv n).2
  have := tendsto_measure_iInter_atTop (μ := D) (fun n => (hs n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at this
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this

/-- A small constant bid costs the optimizer almost nothing at the learner's matching multiplier. -/
lemma small_bid (fmt : AuctionFormat) (ρL : ℝ) (hρL : 0 < ρL) (hEL : 0 < meanLearnerValue D)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ : ℝ≥0, (0 : ℝ) < δ ∧ (δ : ℝ) ≤ 1 ∧ 0 < P fmt D (cst δ) ∧
      ρL / P fmt D (cst δ) * Q fmt D (cst δ) < τ := by
  obtain ⟨δ0, hδ0, hδ01, hm⟩ := exists_mass D hEL
  have key : ∀ δ : ℝ≥0, (0 : ℝ) < δ → (δ : ℝ) ≤ δ0 → 0 < P fmt D (cst δ) := by
    intro δ hδ hle
    exact lt_of_lt_of_le (mul_pos hδ (lt_of_lt_of_le hm (mass_anti D hle))) (P_cst_ge_mass D fmt δ)
  cases fmt
  · -- first price
    set κ := ∫ v in {v : ValuePair | δ0 ≤ (v.1 : ℝ)}, (v.1 : ℝ) ∂D with hκ
    have hκpos : 0 < κ := by
      have h1 : mass D δ0 * δ0 ≤ κ := by
        rw [← setInt_const]
        exact setIntegral_mono_on (integrable_const _).integrableOn (int_vL D).integrableOn (ms_ge _)
          (fun v hv => hv)
      exact lt_of_lt_of_le (mul_pos hm hδ0) h1
    set d : ℝ := min δ0 (τ * κ / (2 * ρL)) with hd
    have hdpos : 0 < d := lt_min hδ0 (by positivity)
    have hdc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hdpos.le
    refine ⟨d.toNNReal, by rw [hdc]; exact hdpos, by rw [hdc]; exact (min_le_left _ _).trans hδ01,
      key _ (by rw [hdc]; exact hdpos) (by rw [hdc]; exact min_le_left _ _), ?_⟩
    have hP : κ ≤ P .firstPrice D (cst d.toNNReal) := by
      refine le_trans ?_ (P_cst_ge D .firstPrice d.toNNReal)
      simp only [hdc]
      refine setIntegral_mono_set (int_vL D).integrableOn
        (Eventually.of_forall fun v => v.1.2.1) (Eventually.of_forall fun v hv => ?_)
      exact le_trans (min_le_left _ _) (show δ0 ≤ (v.1 : ℝ) from hv)
    have hQ : Q .firstPrice D (cst d.toNNReal) ≤ d := by
      have hb : Bdd 1 (cst d.toNNReal) := bdd_cst _ _ (by rw [hdc]; exact (min_le_left _ _).trans hδ01)
      have := integral_mono (int_Q D .firstPrice le_rfl hb) (integrable_const d) (fun v => by
        show roundPayO .firstPrice d.toNNReal v ≤ d
        unfold roundPayO auctionPayO
        split_ifs
        · exact hdc.le
        · exact hdpos.le)
      simpa [Q] using this
    have hPpos : 0 < P .firstPrice D (cst d.toNNReal) := lt_of_lt_of_le hκpos hP
    rw [div_mul_eq_mul_div, div_lt_iff₀ hPpos]
    have h1 : ρL * Q .firstPrice D (cst d.toNNReal) ≤ τ * κ / 2 := by
      have h2 : d ≤ τ * κ / (2 * ρL) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      have := mul_le_mul_of_nonneg_left hQ hρL.le
      nlinarith
    have : τ * κ ≤ τ * P .firstPrice D (cst d.toNNReal) := mul_le_mul_of_nonneg_left hP hτ.le
    have : 0 < τ * κ := mul_pos hτ hκpos
    linarith
  · -- second price
    have hlim := tendsto_mid D
    have hev : ∀ᶠ n : ℕ in atTop,
        D.real {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)} < τ * mass D δ0 / (2 * ρL) :=
      hlim.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < δ0 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ0)
    obtain ⟨n, hn, hn2⟩ := (hev.and hev2).exists
    set d : ℝ := 1 / (n + 1) with hd
    have hdpos : 0 < d := by positivity
    have hdc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hdpos.le
    have hPpos : 0 < P .secondPrice D (cst d.toNNReal) :=
      key _ (by rw [hdc]; exact hdpos) (by rw [hdc]; exact hn2.le)
    refine ⟨d.toNNReal, by rw [hdc]; exact hdpos, by rw [hdc]; exact hn2.le.trans hδ01, hPpos, ?_⟩
    have hP : d * mass D δ0 ≤ P .secondPrice D (cst d.toNNReal) := by
      refine le_trans ?_ (P_cst_ge_mass D .secondPrice d.toNNReal)
      rw [hdc]
      exact mul_le_mul_of_nonneg_left (mass_anti D hn2.le) hdpos.le
    set s := {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < d} with hs
    have hsm : MeasurableSet s :=
      (measurableSet_lt measurable_const meas_vL).inter (measurableSet_lt meas_vL measurable_const)
    have hQ : Q .secondPrice D (cst d.toNNReal) ≤ d * D.real s := by
      have hb : Bdd 1 (cst d.toNNReal) := bdd_cst _ _ (by rw [hdc]; exact hn2.le.trans hδ01)
      have := integral_mono (int_Q D .secondPrice le_rfl hb)
        ((integrable_const d).indicator hsm) (fun v => by
        show roundPayO .secondPrice d.toNNReal v ≤ s.indicator (fun _ => d) v
        unfold roundPayO auctionPayO
        rw [hdc]
        split_ifs with h
        · rcases v.1.2.1.lt_or_eq with h0 | h0
          · rw [Set.indicator_of_mem (show v ∈ s from ⟨h0, h⟩)]; exact h.le
          · simp only
            rw [← h0]
            exact Set.indicator_nonneg (fun _ _ => hdpos.le) _
        · exact Set.indicator_nonneg (fun _ _ => hdpos.le) _)
      rw [integral_indicator hsm, setIntegral_const, smul_eq_mul, mul_comm] at this
      exact this
    rw [div_mul_eq_mul_div, div_lt_iff₀ hPpos]
    have h1 : ρL * D.real s < τ * mass D δ0 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hn
      nlinarith
    have h2 : ρL * Q .secondPrice D (cst d.toNNReal) ≤ d * (ρL * D.real s) := by
      have := mul_le_mul_of_nonneg_left hQ hρL.le
      nlinarith
    have h3 : d * (ρL * D.real s) < d * (τ * mass D δ0 / 2) := mul_lt_mul_of_pos_left h1 hdpos
    have h4 : τ * (d * mass D δ0) ≤ τ * P .secondPrice D (cst d.toNNReal) :=
      mul_le_mul_of_nonneg_left hP hτ.le
    have h5 : 0 < τ * (d * mass D δ0) := mul_pos hτ (mul_pos hdpos hm)
    nlinarith

/-- With `E[v_L] > 0` the benchmark is a real number. -/
lemma bench_real (fmt : AuctionFormat) (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ)
    (hEL : 0 < meanLearnerValue D) : ∃ r : ℝ, lagrangianBenchmark fmt D ρL μ = (r : EReal) := by
  obtain ⟨δ, hδ, hδ1, hP, -⟩ := small_bid D fmt ρL hρL hEL 1 one_pos
  have h := le_bench_det D fmt ρL μ hμ (cst δ) (M := 1) le_rfl (bdd_cst _ _ hδ1)
    (ρL / P fmt D (cst δ)) (div_nonneg hρL.le hP.le) (by rw [div_mul_cancel₀ _ hP.ne'])
  have h' := bench_le D fmt ρL μ
  refine ⟨(lagrangianBenchmark fmt D ρL μ).toReal, (EReal.coe_toReal ?_ ?_).symm⟩
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h'
  · intro hb
    rw [hb] at h
    exact absurd h (not_le.mpr (EReal.bot_lt_coe _))

end Dev.C
end BudgetedAuctionLearning.Robustness
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Thr
open Dev.C

variable (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]

noncomputable def gs (ρL μ lam : ℝ) : ℝ := (dualThreshold fmt D ρL μ lam).toReal

/-- `g★` is a real number in `[g★(0), 0]`, and the supremum defining it is attained. -/
lemma facts (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D) (r : ℝ)
    (hr : lagrangianBenchmark fmt D ρL μ = (r : EReal)) (lam : ℝ) (hl : 0 ≤ lam) :
    dualThreshold fmt D ρL μ lam = ((gs fmt D ρL μ lam : ℝ) : EReal) ∧
    gs fmt D ρL μ 0 ≤ gs fmt D ρL μ lam ∧ gs fmt D ρL μ lam ≤ 0 ∧
    ∀ M : ℝ, 1 < M → ∀ a, Bdd M a → obj fmt D ρL μ lam (gs fmt D ρL μ lam) a ≤ r := by
  have hm : 0 ≤ μ * lam := mul_nonneg hμ hl
  have hle0 : ∀ x : ℝ, dualThreshold fmt D ρL μ x ≤ 0 := by
    intro x
    unfold dualThreshold
    exact iSup_le fun g => iSup_le fun hg => by exact_mod_cast hg.1
  have h0 : ⊥ < dualThreshold fmt D ρL μ 0 := by
    rw [(dual_threshold_at_zero fmt D ρL μ hρL hμ).1, hr, ← EReal.coe_sub, ← EReal.coe_neg,
      ← EReal.coe_div]
    exact EReal.bot_lt_coe _
  have hmono := dual_threshold_monotone fmt D ρL μ hρL hμ (Set.self_mem_Ici) (show lam ∈ Set.Ici (0:ℝ) from hl) hl
  have hne_bot : ∀ x : ℝ, dualThreshold fmt D ρL μ 0 ≤ dualThreshold fmt D ρL μ x →
      dualThreshold fmt D ρL μ x = ((gs fmt D ρL μ x : ℝ) : EReal) := by
    intro x hx
    refine (EReal.coe_toReal ?_ ?_).symm
    · exact ne_top_of_le_ne_top EReal.zero_ne_top (hle0 x)
    · exact (h0.trans_le hx).ne'
  have e0 := hne_bot 0 le_rfl
  have el := hne_bot lam hmono
  refine ⟨el, ?_, ?_, ?_⟩
  · rw [e0, el] at hmono
    exact_mod_cast hmono
  · have := hle0 lam
    rw [el] at this
    exact_mod_cast this
  intro M hM a ha
  set S : Set ℝ := {g | g ≤ 0 ∧ dualFunction fmt D ρL μ lam g ≤ (r : EReal)} with hS
  have hdt : dualThreshold fmt D ρL μ lam = ⨆ (g : ℝ) (_ : g ∈ S), (g : EReal) := by
    unfold dualThreshold; rw [hr]; rfl
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exfalso
      have : dualThreshold fmt D ρL μ lam = ⊥ := by
        rw [hdt, he]; simp
      rw [el] at this
      exact EReal.coe_ne_bot _ this
    · exact hne
  have hbdd : BddAbove S := ⟨0, fun g hg => hg.1⟩
  have hsup : gs fmt D ρL μ lam = sSup S := by
    have h1 : dualThreshold fmt D ρL μ lam = ((sSup S : ℝ) : EReal) := by
      rw [hdt]
      refine le_antisymm (iSup_le fun g => iSup_le fun hg => EReal.coe_le_coe_iff.2 (le_csSup hbdd hg)) ?_
      have hle : (⨆ (g : ℝ) (_ : g ∈ S), (g : EReal)) = ((gs fmt D ρL μ lam : ℝ) : EReal) := by
        rw [← hdt, el]
      rw [hle, EReal.coe_le_coe_iff]
      refine csSup_le hSne fun g hg => ?_
      have : (g : EReal) ≤ ⨆ (g : ℝ) (_ : g ∈ S), (g : EReal) :=
        le_iSup_of_le g (le_iSup_of_le hg le_rfl)
      rw [hle] at this
      exact_mod_cast this
    rw [el] at h1
    exact_mod_cast h1
  have hcl : IsClosed {g : ℝ | obj fmt D ρL μ lam g a ≤ r} := by
    unfold obj
    exact isClosed_le (by fun_prop) continuous_const
  have hsub : S ⊆ {g : ℝ | obj fmt D ρL μ lam g a ≤ r} := by
    intro g hg
    have := (dual_le D fmt ρL μ lam g hm hM r).1 hg.2 a ha
    exact_mod_cast this
  rw [hsup]
  exact closure_minimal hsub hcl (csSup_mem_closure hSne hbdd)

lemma gs_mono (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D) :
    MonotoneOn (gs fmt D ρL μ) (Set.Ici 0) := by
  obtain ⟨r, hr⟩ := bench_real D fmt ρL μ hρL hμ hEL
  intro a ha b hb hab
  have := dual_threshold_monotone fmt D ρL μ hρL hμ ha hb hab
  rw [(facts fmt D ρL μ hρL hμ hEL r hr a ha).1, (facts fmt D ρL μ hρL hμ hEL r hr b hb).1] at this
  exact_mod_cast this

end Dev.Thr
end BudgetedAuctionLearning.Robustness
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness

open Dev.C Dev.Thr in
theorem chk_smoothed_dual_properties (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]
    (ρL μ sig : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D) (hsig : 0 < sig) :
    MonotoneOn (smoothedThreshold fmt D ρL μ sig) (Set.Ici 0) ∧
    (⊥ < dualThreshold fmt D ρL μ 0 ∧
      ∀ lam, 0 ≤ lam →
        dualThreshold fmt D ρL μ 0 ≤ ((smoothedThreshold fmt D ρL μ sig lam : ℝ) : EReal) ∧
          smoothedThreshold fmt D ρL μ sig lam ≤ 0) ∧
    (∀ lam, 0 ≤ lam → dualThreshold fmt D ρL μ lam = 0 → smoothedThreshold fmt D ρL μ sig lam = 0) ∧
    (∀ lam, 0 ≤ lam →
      dualFunction fmt D ρL μ lam (smoothedThreshold fmt D ρL μ sig lam) ≤
        lagrangianBenchmark fmt D ρL μ + ((μ * sig : ℝ) : EReal)) ∧
    (∀ lam ε, 0 ≤ lam → 0 ≤ ε →
      0 ≤ smoothedThreshold fmt D ρL μ sig (lam + ε) - smoothedThreshold fmt D ρL μ sig lam ∧
        smoothedThreshold fmt D ρL μ sig (lam + ε) - smoothedThreshold fmt D ρL μ sig lam ≤
          -(ε / sig) * (dualThreshold fmt D ρL μ lam).toReal) := by
  obtain ⟨r, hr⟩ := bench_real D fmt ρL μ hρL hμ hEL
  have F := facts fmt D ρL μ hρL hμ hEL r hr
  have hmono := gs_mono fmt D ρL μ hρL hμ hEL
  set g := gs fmt D ρL μ with hgdef
  set s := smoothedThreshold fmt D ρL μ sig with hsdef
  have hs : ∀ lam, s lam = (1 / sig) * ∫ x in lam..(lam + sig), g x := fun lam => rfl
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hb
    refine MonotoneOn.intervalIntegrable (hmono.mono fun x hx => ?_)
    exact le_trans (le_min ha hb) hx.1
  have hconst : ∀ a c : ℝ, (∫ _ in a..(a + sig), c) = sig * c := by
    intro a c
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  -- the average lies between the end values
  have hbetween : ∀ lam, 0 ≤ lam → g lam ≤ s lam ∧ s lam ≤ g (lam + sig) := by
    intro lam hl
    have hl' : 0 ≤ lam + sig := by linarith
    have h1 : sig * g lam ≤ ∫ x in lam..(lam + sig), g x := by
      rw [← hconst lam]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint _ _ hl hl') ?_
      intro x hx
      exact hmono hl (le_trans hl hx.1) hx.1
    have h2 : (∫ x in lam..(lam + sig), g x) ≤ sig * g (lam + sig) := by
      rw [← hconst lam]
      refine intervalIntegral.integral_mono_on (by linarith) (hint _ _ hl hl') intervalIntegrable_const ?_
      intro x hx
      exact hmono (le_trans hl hx.1) hl' hx.2
    rw [hs, one_div_mul_eq_div]
    exact ⟨by rw [le_div_iff₀ hsig]; linarith, by rw [div_le_iff₀ hsig]; linarith⟩
  have hs0 : ∀ lam, 0 ≤ lam → g 0 ≤ s lam ∧ s lam ≤ 0 := fun lam hl =>
    ⟨((F lam hl).2.1).trans (hbetween lam hl).1,
      (hbetween lam hl).2.trans (F (lam + sig) (by linarith)).2.2.1⟩
  have hdiff : ∀ lam ε, 0 ≤ lam → 0 ≤ ε →
      0 ≤ s (lam + ε) - s lam ∧ s (lam + ε) - s lam ≤ -(ε / sig) * g lam := by
    intro lam ε hl he
    have h1 : 0 ≤ lam + sig := by linarith
    have h2 : 0 ≤ lam + ε := by linarith
    have h3 : 0 ≤ lam + ε + sig := by linarith
    have h4 : 0 ≤ lam + sig + ε := by linarith
    have e : s (lam + ε) - s lam = (1 / sig) *
        ((∫ x in lam..(lam + sig), g (x + ε)) - ∫ x in lam..(lam + sig), g x) := by
      rw [hs, hs, intervalIntegral.integral_comp_add_right, mul_sub]
      congr 3
      ring_nf
    have hge : (∫ x in lam..(lam + sig), g x) ≤ ∫ x in lam..(lam + sig), g (x + ε) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint _ _ hl h1) ?_ ?_
      · have := (hint (lam + ε) (lam + sig + ε) h2 h4).comp_add_right ε
        simpa using this
      · intro x hx
        have hx0 : 0 ≤ x := le_trans hl hx.1
        exact hmono hx0 (show 0 ≤ x + ε by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [e]
      exact mul_nonneg (by positivity) (by linarith)
    have e2 : (∫ x in lam..(lam + sig), g (x + ε)) - ∫ x in lam..(lam + sig), g x =
        (∫ x in (lam + sig)..(lam + sig + ε), g x) - ∫ x in lam..(lam + ε), g x := by
      rw [intervalIntegral.integral_comp_add_right]
      have a1 := intervalIntegral.integral_add_adjacent_intervals (hint _ _ hl h2)
        (hint _ _ h2 (show 0 ≤ lam + sig + ε from h4))
      have a2 := intervalIntegral.integral_add_adjacent_intervals (hint _ _ hl h1) (hint _ _ h1 h4)
      linarith
    have u1 : (∫ x in (lam + sig)..(lam + sig + ε), g x) ≤ 0 := by
      have : (∫ x in (lam + sig)..(lam + sig + ε), g x) ≤ ∫ _ in (lam + sig)..(lam + sig + ε), (0:ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith) (hint _ _ h1 h4) intervalIntegrable_const ?_
        intro x hx
        exact (F x (le_trans h1 hx.1)).2.2.1
      simpa using this
    have u2 : ε * g lam ≤ ∫ x in lam..(lam + ε), g x := by
      have : (∫ _ in lam..(lam + ε), g lam) ≤ ∫ x in lam..(lam + ε), g x := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint _ _ hl h2) ?_
        intro x hx
        exact hmono hl (le_trans hl hx.1) hx.1
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
      exact this
    rw [e, e2]
    have : -(ε / sig) * g lam = (1 / sig) * (-(ε * g lam)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have := (hdiff a (b - a) ha (by linarith)).1
    rw [add_sub_cancel] at this
    linarith
  · rw [(F 0 le_rfl).1]
    exact EReal.bot_lt_coe _
  · intro lam hl
    refine ⟨?_, (hs0 lam hl).2⟩
    rw [(F 0 le_rfl).1, EReal.coe_le_coe_iff]
    exact (hs0 lam hl).1
  · intro lam hl h0
    have hg0 : g lam = 0 := by
      have := (F lam hl).1
      rw [h0] at this
      exact_mod_cast this.symm
    have h1 := (hbetween lam hl).1
    have h2 := (hs0 lam hl).2
    linarith
  · intro lam hl
    have hls : 0 ≤ lam + sig := by linarith
    have hb := hbetween lam hl
    have h1 := shifted_dual_bound fmt D ρL μ hρL hμ hEL lam 0 hl (by linarith)
    have h2 := shifted_dual_bound fmt D ρL μ hρL hμ hEL lam sig hl hls
    rw [add_zero, max_self, neg_zero, max_self, mul_zero, mul_zero, sub_zero] at h1
    rw [max_eq_left hsig.le, max_eq_right (by linarith : -sig ≤ 0), mul_zero, sub_zero] at h2
    change dualFunction fmt D ρL μ lam (g lam) ≤ _ at h1
    change dualFunction fmt D ρL μ lam (g (lam + sig)) ≤ _ at h2
    rw [hr, ← EReal.coe_add] at h1 h2 ⊢
    have hm : 0 ≤ μ * lam := mul_nonneg hμ hl
    refine (dual_le D fmt ρL μ lam _ hm one_lt_two _).2 fun a ha => ?_
    have a1 := (dual_le D fmt ρL μ lam _ hm one_lt_two _).1 h1 a ha
    have a2 := (dual_le D fmt ρL μ lam _ hm one_lt_two _).1 h2 a ha
    rw [EReal.coe_le_coe_iff] at a1 a2 ⊢
    have hms : 0 ≤ μ * sig := mul_nonneg hμ hsig.le
    unfold obj at a1 a2 ⊢
    rcases le_total 0 (ρL - lam * P fmt D a) with hc | hc
    · have := mul_le_mul_of_nonneg_right hb.2 hc
      linarith
    · have := mul_le_mul_of_nonpos_right hb.1 hc
      linarith
  · intro lam ε hl he
    exact hdiff lam ε hl he

end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_smoothed_dual_properties := @BudgetedAuctionLearning.Robustness.chk_smoothed_dual_properties
