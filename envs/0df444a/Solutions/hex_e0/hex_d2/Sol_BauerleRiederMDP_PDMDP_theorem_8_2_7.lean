-- Prove2me | solution 1 for BauerleRiederMDP.PDMDP.theorem_8_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:54:01.228771+00:00
-- url     : https://prove2.me/submissions/37775f7f-dcf1-46ab-b6c9-a7bb5ae0608e

import Mathlib
import Definitions.hex_0f.hex_5b.Def_BauerleRiederMDP_PDMDP_Model_ConvexLinearConcave
import Definitions.hex_6c.hex_de.Def_BauerleRiederMDP_PDMDP_JumpModel_ContinuityCompactness
import Definitions.hex_c8.hex_dd.Def_BauerleRiederMDP_PDMDP_JumpModel_IsUpperBounding
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_d3.hex_07.Def_BauerleRiederMDP_PDMDP_JumpModel_UncontrolledFlow
import Theorems.hex_4d.hex_c0.Thm_BauerleRiederMDP_PDMDP_theorem_8_2_6
import Theorems.hex_ad.hex_70.Thm_BauerleRiederMDP_PDMDP_PD_Vpi_eq_Jinf
import Theorems.hex_2b.hex_66.Thm_BauerleRiederMDP_PDMDP_PD_usc_relaxed_L
import Theorems.hex_ac.hex_81.Thm_BauerleRiederMDP_PDMDP_PD_relaxed_selection
import Theorems.hex_8a.hex_22.Thm_BauerleRiederMDP_PDMDP_PD_uncontrolled_maximizer
import Theorems.hex_4d.hex_d0.Thm_BauerleRiederMDP_PDMDP_PD_convex_maximizer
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

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
namespace BauerleRiederMDP.PDMDP.PD.Str
theorem ei_mono {S : Type*} [MeasurableSpace S] (μ : Measure S) {v w : S → EReal}
    (h : ∀ x, v x ≤ w x) : erealIntegral μ v ≤ erealIntegral μ w := by
  unfold erealIntegral
  refine add_le_add ?_ ?_
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (sup_le_sup_right (h x) _))
  · refine EReal.neg_le_neg_iff.2 ?_
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.2 (h x)) _))
theorem posPart_coe (r : ℝ) : ((r : EReal) ⊔ 0).toENNReal = ENNReal.ofReal r := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left (EReal.coe_nonneg.2 h)]
    simp
  · rw [max_eq_right (EReal.coe_nonpos.2 h), ENNReal.ofReal_of_nonpos h]
    simp
theorem pt_identity (e : EReal) (h : ℝ) (hh : 0 ≤ h) :
    ((e + h) ⊔ 0).toENNReal + ((-e) ⊔ 0).toENNReal =
      (e ⊔ 0).toENNReal + ENNReal.ofReal h + ((-(e + h)) ⊔ 0).toENNReal := by
  induction e with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg]
    simp only [posPart_coe]
    rcases le_total 0 r with h1 | h1
    · have h2 : 0 ≤ r + h := by linarith
      rw [ENNReal.ofReal_of_nonpos (by linarith : -r ≤ 0),
        ENNReal.ofReal_of_nonpos (by linarith : -(r + h) ≤ 0), ENNReal.ofReal_add h1 hh]
    · rcases le_total 0 (r + h) with h2 | h2
      · rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos (by linarith : -(r + h) ≤ 0),
          ← ENNReal.ofReal_add h2 (by linarith)]
        simp
      · rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2,
          add_assoc, ← ENNReal.ofReal_add hh (by linarith)]
        simp
theorem arith (a n p h n' : ENNReal) (ha : a ≤ p + h) (hp : p < ⊤) (hh : h < ⊤)
    (heq : a + n = p + h + n') :
    (a : EReal) + -(n' : EReal) ≤ ((p : EReal) + -(n : EReal)) + (h : EReal) := by
  by_cases hn' : n' = ⊤
  · subst hn'; simp
  have hn : n ≠ ⊤ := by
    intro hn; subst hn
    rw [add_top] at heq
    exact absurd heq.symm (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hp.ne, hh.ne⟩, hn'⟩)
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hp.ne, hh.ne⟩) ha
  lift a to NNReal using ha'
  lift n to NNReal using hn
  lift n' to NNReal using hn'
  lift p to NNReal using hp.ne
  lift h to NNReal using hh.ne
  have heq' : (a : ℝ) + n = p + h + n' := by
    have := congrArg ENNReal.toReal heq
    simpa [ENNReal.toReal_add] using this
  simp only [EReal.coe_nnreal_eq_coe_real]
  rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith
theorem pos_add_le (e : EReal) (h : ℝ) (_hh : 0 ≤ h) :
    ((e + h) ⊔ 0).toENNReal ≤ (e ⊔ 0).toENNReal + ENNReal.ofReal h := by
  induction e with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add]
    simp only [posPart_coe]
    exact ENNReal.ofReal_add_le
theorem ei_add_le {S : Type*} [MeasurableSpace S] (μ : Measure S) (u : S → EReal)
    (hu : Measurable u) (hP : ∫⁻ x, (u x ⊔ 0).toENNReal ∂μ < ⊤) (h : S → ℝ) (hh : Measurable h)
    (hh0 : ∀ x, 0 ≤ h x) (hH : ∫⁻ x, ENNReal.ofReal (h x) ∂μ < ⊤) :
    erealIntegral μ (fun x => u x + (h x : EReal)) ≤
      erealIntegral μ u + ((∫⁻ x, ENNReal.ofReal (h x) ∂μ : ENNReal) : EReal) := by
  have huh : Measurable fun x => u x + (h x : EReal) := hu.add hh.coe_real_ereal
  have m1 : Measurable fun x => ((u x + (h x : EReal)) ⊔ 0).toENNReal :=
    (huh.sup measurable_const).ereal_toENNReal
  have m2 : Measurable fun x => (u x ⊔ 0).toENNReal := (hu.sup measurable_const).ereal_toENNReal
  have m3 : Measurable fun x => ENNReal.ofReal (h x) := hh.ennreal_ofReal
  have heq := congrArg (fun F => ∫⁻ x, F x ∂μ) (funext fun x => pt_identity (u x) (h x) (hh0 x))
  simp only at heq
  have m23 : Measurable fun x => (u x ⊔ 0).toENNReal + ENNReal.ofReal (h x) := m2.add m3
  rw [lintegral_add_left m1, lintegral_add_left m23, lintegral_add_left m2] at heq
  unfold erealIntegral
  exact arith _ _ _ _ _ ((lintegral_mono fun x => pos_add_le (u x) (h x) (hh0 x)).trans
    (lintegral_add_left m2 _).le) hP hH heq
section stagelemmas
variable {S Act : Type*} [MeasurableSpace S]
theorem ei_le_pos (μ : Measure S) (v : S → EReal) :
    erealIntegral μ v ≤ ((∫⁻ x, (v x ⊔ 0).toENNReal ∂μ : ENNReal) : EReal) := by
  unfold erealIntegral
  exact add_le_of_nonpos_right (by rw [EReal.neg_le, neg_zero]; exact EReal.coe_ennreal_nonneg _)
theorem ei_zero (μ : Measure S) : erealIntegral μ (fun _ => (0 : EReal)) = 0 := by
  simp [erealIntegral]
theorem L_mono (D : StageModel S Act) {v w : S → EReal} (h : ∀ x, v x ≤ w x) (x : S) (a : Act) :
    D.L v x a ≤ D.L w x a :=
  add_le_add le_rfl (ei_mono _ h)
theorem T_mono (D : StageModel S Act) {v w : S → EReal} (h : ∀ x, v x ≤ w x) (x : S) :
    D.T v x ≤ D.T w x :=
  iSup_mono fun a => L_mono D h x a
variable {D : StageModel S Act} {b : S → ℝ} {cr α : ℝ}
theorem pos_lint_le (hB : StageBounds D b cr α) (v : S → EReal) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, v x ≤ ((c * b x : ℝ) : EReal)) (x : S) (a : Act) :
    ∫⁻ z, (v z ⊔ 0).toENNReal ∂(D.kern x a) ≤ ENNReal.ofReal (c * (α * b x)) := by
  calc ∫⁻ z, (v z ⊔ 0).toENNReal ∂(D.kern x a)
      ≤ ∫⁻ z, ENNReal.ofReal c * ENNReal.ofReal (b z) ∂(D.kern x a) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul hc, ← posPart_coe]
        exact EReal.toENNReal_le_toENNReal (sup_le_sup_right (hv z) _)
    _ = ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (b z) ∂(D.kern x a) :=
        lintegral_const_mul _ hB.b_meas.ennreal_ofReal
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (α * b x) := by gcongr; exact hB.kern_b x a
    _ = ENNReal.ofReal (c * (α * b x)) := (ENNReal.ofReal_mul hc).symm
theorem coe_ofReal_le (r : ℝ) (hr : 0 ≤ r) {e : ENNReal} (he : e ≤ ENNReal.ofReal r) :
    (e : EReal) ≤ (r : EReal) := by
  calc (e : EReal) ≤ ((ENNReal.ofReal r : ENNReal) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 he
    _ = (r : EReal) := by rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
theorem L_le (hB : StageBounds D b cr α) (v : S → EReal) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, v x ≤ ((c * b x : ℝ) : EReal)) (x : S) (a : Act) :
    D.L v x a ≤ (((cr + α * c) * b x : ℝ) : EReal) := by
  have hbx := hB.b_nonneg x
  have h1 : erealIntegral (D.kern x a) v ≤ ((c * (α * b x) : ℝ) : EReal) :=
    (ei_le_pos _ v).trans (coe_ofReal_le _ (by have := hB.α_nonneg; positivity)
      (pos_lint_le hB v c hc hv x a))
  calc D.L v x a ≤ ((cr * b x : ℝ) : EReal) + ((c * (α * b x) : ℝ) : EReal) :=
        add_le_add (hB.rew_le x a) h1
    _ = (((cr + α * c) * b x : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
theorem L_add_le (hB : StageBounds D b cr α) (u : S → EReal) (hu : Measurable u) (c : ℝ)
    (hc : 0 ≤ c) (hv : ∀ x, u x ≤ ((c * b x : ℝ) : EReal)) (k : ℝ) (hk : 0 ≤ k) (x : S) (a : Act) :
    D.L (fun y => u y + ((k * b y : ℝ) : EReal)) x a ≤ D.L u x a + ((α * k * b x : ℝ) : EReal) := by
  have hbx := hB.b_nonneg x
  have hα0 := hB.α_nonneg
  have hP := pos_lint_le hB u c hc hv x a
  have hH : ∫⁻ z, ENNReal.ofReal (k * b z) ∂(D.kern x a) ≤ ENNReal.ofReal (α * k * b x) := by
    calc ∫⁻ z, ENNReal.ofReal (k * b z) ∂(D.kern x a)
        = ∫⁻ z, ENNReal.ofReal k * ENNReal.ofReal (b z) ∂(D.kern x a) := by
          congr 1; funext z; rw [ENNReal.ofReal_mul hk]
      _ = ENNReal.ofReal k * ∫⁻ z, ENNReal.ofReal (b z) ∂(D.kern x a) :=
          lintegral_const_mul _ hB.b_meas.ennreal_ofReal
      _ ≤ ENNReal.ofReal k * ENNReal.ofReal (α * b x) := by gcongr; exact hB.kern_b x a
      _ = ENNReal.ofReal (α * k * b x) := by rw [← ENNReal.ofReal_mul hk]; congr 1; ring
  have key := ei_add_le (D.kern x a) u hu (lt_of_le_of_lt hP ENNReal.ofReal_lt_top)
    (fun y => k * b y) (measurable_const.mul hB.b_meas) (fun y => mul_nonneg hk (hB.b_nonneg y))
    (lt_of_le_of_lt hH ENNReal.ofReal_lt_top)
  unfold StageModel.L
  rw [add_assoc]
  refine add_le_add le_rfl (key.trans (add_le_add le_rfl ?_))
  exact coe_ofReal_le _ (by positivity) hH
end stagelemmas
theorem upperSemicontinuous_sup {S Act : Type*} [TopologicalSpace S] [TopologicalSpace Act]
    [CompactSpace Act] (g : S × Act → EReal) (hg : UpperSemicontinuous g) :
    UpperSemicontinuous fun x => ⨆ a, g (x, a) := by
  intro x y hy
  obtain ⟨y', h1, h2⟩ := exists_between hy
  have : ∀ a ∈ (Set.univ : Set Act), ∀ᶠ z : S × Act in 𝓝 (x, a), g (z.1, z.2) < y' := by
    intro a _
    exact hg (x, a) y' (lt_of_le_of_lt (le_iSup (fun a => g (x, a)) a) h1)
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun x' a => g (x', a) < y') this] with x' hx'
  exact lt_of_le_of_lt (iSup_le fun a => (hx' a trivial).le) h2
theorem usc_slice {S Act : Type*} [TopologicalSpace S] [TopologicalSpace Act]
    (g : S × Act → EReal) (hg : UpperSemicontinuous g) (x : S) :
    UpperSemicontinuous fun a => g (x, a) := by
  intro a y hy
  exact ((Continuous.prodMk_right x).tendsto a).eventually (hg (x, a) y hy)
theorem mem_IBbPlus_of {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {b : S → ℝ} (v : S → EReal) (hv : UpperSemicontinuous v) (c : ℝ)
    (hc : 0 ≤ c) (hb : ∀ x, 0 ≤ b x) (hle : ∀ x, v x ≤ ((c * b x : ℝ) : EReal)) : v ∈ IBbPlus b :=
  ⟨hv.measurable, fun x => ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle x),
    c, hc, fun x => sup_le (hle x) (EReal.coe_nonneg.2 (mul_nonneg hc (hb x)))⟩
theorem ei_tendsto_antitone {S : Type*} [MeasurableSpace S] (μ : Measure S) (w : ℕ → S → EReal)
    (hw : ∀ n, Measurable (w n)) (hanti : ∀ x, Antitone fun n => w n x)
    (h0 : ∫⁻ x, (w 0 x ⊔ 0).toENNReal ∂μ < ⊤) :
    Tendsto (fun n => erealIntegral μ (w n)) atTop
      (𝓝 (erealIntegral μ fun x => ⨅ n, w n x)) := by
  have hφ : Continuous fun e : EReal => (e ⊔ 0).toENNReal :=
    EReal.continuous_toENNReal.comp (continuous_id.sup continuous_const)
  have hψ : Continuous fun e : EReal => ((-e) ⊔ 0).toENNReal :=
    EReal.continuous_toENNReal.comp (continuous_neg.sup continuous_const)
  have hlim : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (⨅ n, w n x)) :=
    fun x => tendsto_atTop_iInf (hanti x)
  have hP : Tendsto (fun n => ∫⁻ x, (w n x ⊔ 0).toENNReal ∂μ) atTop
      (𝓝 (∫⁻ x, ((⨅ n, w n x) ⊔ 0).toENNReal ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun n => ((hw n).sup measurable_const).ereal_toENNReal.aemeasurable)
      (Eventually.of_forall fun x => ?_) h0.ne (Eventually.of_forall fun x => ?_)
    · intro m n hmn
      exact EReal.toENNReal_le_toENNReal (sup_le_sup_right (hanti x hmn) _)
    · exact (hφ.tendsto _).comp (hlim x)
  have hN : Tendsto (fun n => ∫⁻ x, ((-w n x) ⊔ 0).toENNReal ∂μ) atTop
      (𝓝 (∫⁻ x, ((-(⨅ n, w n x)) ⊔ 0).toENNReal ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => ((hw n).neg.sup measurable_const).ereal_toENNReal.aemeasurable)
      (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · intro m n hmn
      exact EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.2 (hanti x hmn)) _)
    · exact (hψ.tendsto _).comp (hlim x)
  have hPfin : (∫⁻ x, ((⨅ n, w n x) ⊔ 0).toENNReal ∂μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (sup_le_sup_right (iInf_le _ 0) _)) h0
  have hc1 := (continuous_coe_ennreal_ereal.tendsto _).comp hP
  have hc2 := (continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp hN)
  have hadd := (EReal.continuousAt_add
    (p := (((∫⁻ x, ((⨅ n, w n x) ⊔ 0).toENNReal ∂μ : ENNReal) : EReal),
      -(((∫⁻ x, ((-(⨅ n, w n x)) ⊔ 0).toENNReal ∂μ : ENNReal) : EReal))))
    (Or.inl (by simpa [EReal.coe_ennreal_eq_top_iff] using hPfin.ne))
    (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp (hc1.prodMk_nhds hc2)
  exact hadd
noncomputable def vseq {S Act : Type*} [MeasurableSpace S] (D : StageModel S Act) (f : S → Act) (v : S → EReal) :
    ℕ → S → EReal
  | 0 => v
  | n + 1 => fun x => D.L (vseq D f v n) x (f x)
noncomputable def Tn {S Act : Type*} [MeasurableSpace S] (D : StageModel S Act) :
    ℕ → S → EReal
  | 0 => fun _ => 0
  | n + 1 => D.T (Tn D n)
end BauerleRiederMDP.PDMDP.PD.Str
namespace BauerleRiederMDP.PDMDP.PD
theorem StageBounds.le_Jinf_of_le_L {S Act : Type*} [MeasurableSpace S] {D : StageModel S Act}
    {b : S → ℝ} {cr α : ℝ} (hB : StageBounds D b cr α) (v : S → EReal) (hv_meas : Measurable v)
    (cv : ℝ) (hv : ∀ x, v x ≤ ((cv * b x : ℝ) : EReal)) (f : S → Act)
    (hTf : ∀ w : S → EReal, Measurable w → Measurable fun x => D.L w x (f x))
    (hf : ∀ x, v x ≤ D.L v x (f x)) : ∀ x, v x ≤ D.Jinf (fun _ => f) x := by
  have hα0 := hB.α_nonneg
  have hα1 := hB.α_lt
  have hcr := hB.cr_nonneg
  set cg := cr / (1 - α) with hcg
  have hcg0 : 0 ≤ cg := div_nonneg hcr (by linarith)
  have hcgfix : cr + α * cg = cg := by
    have hne : (1 - α) ≠ 0 := ne_of_gt (by linarith)
    rw [hcg]; field_simp; ring
  set g : ℕ → S → EReal := fun n => D.J n (fun _ => f) with hg
  have hg_succ : ∀ n x, g (n + 1) x = D.L (g n) x (f x) := fun n x => rfl
  have hg_meas : ∀ n, Measurable (g n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact hTf _ ih
  have hg_le : ∀ n x, g n x ≤ ((cg * b x : ℝ) : EReal) := by
    intro n
    induction n with
    | zero =>
      intro x
      exact EReal.coe_nonneg.2 (mul_nonneg hcg0 (hB.b_nonneg x))
    | succ n ih =>
      intro x
      rw [hg_succ]
      have := Str.L_le hB (g n) cg hcg0 ih x (f x)
      rwa [hcgfix] at this
  set cv' := max cv 0 with hcv'
  have hcv'0 : 0 ≤ cv' := le_max_right _ _
  have hA : ∀ n x, v x ≤ Str.vseq D f v n x := by
    intro n
    induction n with
    | zero => intro x; exact le_rfl
    | succ n ih =>
      intro x
      exact (hf x).trans (Str.L_mono D ih x (f x))
  have hB' : ∀ n x, Str.vseq D f v n x ≤ g n x + ((α ^ n * cv' * b x : ℝ) : EReal) := by
    intro n
    induction n with
    | zero =>
      intro x
      have h0 : g 0 x = 0 := rfl
      rw [h0, zero_add, pow_zero, one_mul]
      exact (hv x).trans (EReal.coe_le_coe_iff.2
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hB.b_nonneg x)))
    | succ n ih =>
      intro x
      have h1 : Str.vseq D f v (n + 1) x = D.L (Str.vseq D f v n) x (f x) := rfl
      rw [h1, hg_succ]
      refine (Str.L_mono D ih x (f x)).trans ?_
      refine (Str.L_add_le hB (g n) (hg_meas n) cg hcg0 (hg_le n) (α ^ n * cv')
        (by positivity) x (f x)).trans (le_of_eq ?_)
      congr 2
      ring
  intro x
  have hlim : Tendsto (fun n => ((α ^ n * cv' * b x : ℝ) : EReal)) atTop (𝓝 0) := by
    have : Tendsto (fun n => α ^ n * cv' * b x) atTop (𝓝 (0 * cv' * b x)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const _).mul_const _
    rw [zero_mul, zero_mul] at this
    exact (continuous_coe_real_ereal.tendsto _).comp this
  have hls : limsup (fun n => ((α ^ n * cv' * b x : ℝ) : EReal)) atTop = 0 := hlim.limsup_eq
  have h1 : v x ≤ limsup (fun n => g n x + ((α ^ n * cv' * b x : ℝ) : EReal)) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun n => (hA n x).trans (hB' n x))
  have h2 := EReal.limsup_add_le (f := atTop) (u := fun n => g n x)
    (v := fun n => ((α ^ n * cv' * b x : ℝ) : EReal)) (Or.inr (by rw [hls]; exact EReal.zero_ne_top))
    (Or.inr (by rw [hls]; exact EReal.zero_ne_bot))
  rw [hls, add_zero] at h2
  exact h1.trans h2
theorem StageBounds.structure_thm {S Act : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [TopologicalSpace Act] [CompactSpace Act] [Nonempty Act]
    {D : StageModel S Act} {b : S → ℝ} {cr α : ℝ} (hB : StageBounds D b cr α)
    (hb_cont : Continuous b)
    (hL : ∀ v : S → EReal, v ∈ IBbPlus b → UpperSemicontinuous v →
      UpperSemicontinuous fun p : S × Act => D.L v p.1 p.2)
    (F : Set (S → Act))
    (hsel : ∀ g : S × Act → EReal, UpperSemicontinuous g →
      ∃ f ∈ F, ∀ x, g (x, f x) = ⨆ a, g (x, a))
    (hFmeas : ∀ f ∈ F, ∀ w : S → EReal, Measurable w → Measurable fun x => D.L w x (f x)) :
    ∃ J : S → EReal, J ∈ IBbPlus b ∧ UpperSemicontinuous J ∧ (∀ x, J x = D.T J x) ∧
      (∀ (π : ℕ → S → Act) x, D.Jinf π x ≤ J x) ∧
      ∃ f ∈ F, (∀ x, D.L J x (f x) = J x) ∧ ∀ x, D.Jinf (fun _ => f) x = J x := by
  have hα0 := hB.α_nonneg
  have hα1 := hB.α_lt
  have hcr := hB.cr_nonneg
  have hne : (1 - α) ≠ 0 := ne_of_gt (by linarith)
  have hpos : 0 < 1 - α := by linarith
  have hb0 := hB.b_nonneg
  set cg := cr / (1 - α) with hcg
  have hcg0 : 0 ≤ cg := div_nonneg hcr hpos.le
  have hcgfix : cr + α * cg = cg := by
    rw [hcg]; field_simp; ring
  have hTn : ∀ n, UpperSemicontinuous (Str.Tn D n) ∧
      ∀ x, Str.Tn D n x ≤ ((cg * b x : ℝ) : EReal) := by
    intro n
    induction n with
    | zero =>
      exact ⟨upperSemicontinuous_const, fun x => EReal.coe_nonneg.2 (mul_nonneg hcg0 (hb0 x))⟩
    | succ n ih =>
      refine ⟨Str.upperSemicontinuous_sup (fun p : S × Act => D.L (Str.Tn D n) p.1 p.2)
        (hL _ (Str.mem_IBbPlus_of _ ih.1 cg hcg0 hb0 ih.2) ih.1), fun x => ?_⟩
      exact iSup_le fun a => by
        have := Str.L_le hB _ cg hcg0 ih.2 x a
        rwa [hcgfix] at this
  have hTn_meas : ∀ n, Measurable (Str.Tn D n) := fun n => (hTn n).1.measurable
  have hdec : ∀ n x, Str.Tn D (n + 1) x ≤ Str.Tn D n x + ((α ^ n * cr * b x : ℝ) : EReal) := by
    intro n
    induction n with
    | zero =>
      intro x
      have h0 : Str.Tn D 0 x = 0 := rfl
      rw [h0, zero_add, pow_zero, one_mul]
      refine iSup_le fun a => ?_
      have := Str.L_le hB (fun _ => (0 : EReal)) 0 le_rfl
        (fun y => by simp) x a
      exact this.trans (le_of_eq (by congr 1; ring))
    | succ n ih =>
      intro x
      refine iSup_le fun a => ?_
      refine (Str.L_mono D ih x a).trans ((Str.L_add_le hB (Str.Tn D n) (hTn_meas n) cg hcg0
        (hTn n).2 (α ^ n * cr) (by positivity) x a).trans
        (add_le_add (le_iSup (fun a => D.L (Str.Tn D n) x a) a) (le_of_eq ?_)))
      congr 1
      ring
  set δ : ℕ → ℝ := fun n => cr * α ^ n / (1 - α) with hδdef
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => div_nonneg (mul_nonneg hcr (pow_nonneg hα0 n)) hpos.le
  have hδrel : ∀ n, α ^ n * cr + δ (n + 1) = δ n := by
    intro n; simp only [hδdef]; field_simp; ring
  have hαδ : ∀ n, α * δ n = δ (n + 1) := by
    intro n; simp only [hδdef]; field_simp; ring
  set w : ℕ → S → EReal := fun n x => Str.Tn D n x + ((δ n * b x : ℝ) : EReal) with hwdef
  have hw_anti : ∀ n x, w (n + 1) x ≤ w n x := by
    intro n x
    calc w (n + 1) x = Str.Tn D (n + 1) x + ((δ (n + 1) * b x : ℝ) : EReal) := rfl
      _ ≤ (Str.Tn D n x + ((α ^ n * cr * b x : ℝ) : EReal)) + ((δ (n + 1) * b x : ℝ) : EReal) :=
          add_le_add (hdec n x) le_rfl
      _ = w n x := by
          rw [add_assoc, ← EReal.coe_add]
          show _ = Str.Tn D n x + ((δ n * b x : ℝ) : EReal)
          congr 2
          rw [← hδrel n]
          ring
  have anti : ∀ x, Antitone fun n => w n x := fun x => antitone_nat_of_succ_le fun n => hw_anti n x
  have hw_usc : ∀ n, UpperSemicontinuous (w n) := by
    intro n
    exact (hTn n).1.add' (continuous_coe_real_ereal.comp
      (continuous_const.mul hb_cont)).upperSemicontinuous
      (fun x => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  have hw_le : ∀ n x, w n x ≤ (((cg + δ n) * b x : ℝ) : EReal) := by
    intro n x
    calc w n x ≤ ((cg * b x : ℝ) : EReal) + ((δ n * b x : ℝ) : EReal) :=
          add_le_add ((hTn n).2 x) le_rfl
      _ = (((cg + δ n) * b x : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  have hwI : ∀ n, w n ∈ IBbPlus b := fun n =>
    Str.mem_IBbPlus_of _ (hw_usc n) (cg + δ n) (add_nonneg hcg0 (hδ0 n)) hb0 (hw_le n)
  have hw_meas : ∀ n, Measurable (w n) := fun n => (hw_usc n).measurable
  set J : S → EReal := fun x => ⨅ n, w n x with hJdef
  have hJusc : UpperSemicontinuous J := upperSemicontinuous_iInf hw_usc
  have hJle : ∀ x, J x ≤ ((δ 0 * b x : ℝ) : EReal) := by
    intro x
    refine (iInf_le _ 0).trans (le_of_eq ?_)
    show Str.Tn D 0 x + _ = _
    rw [show Str.Tn D 0 x = 0 from rfl, zero_add]
  have hJ : J ∈ IBbPlus b := Str.mem_IBbPlus_of J hJusc (δ 0) (hδ0 0) hb0 hJle
  have hTw : ∀ n x, D.T (w n) x ≤ w (n + 1) x := by
    intro n x
    refine iSup_le fun a => ?_
    refine (Str.L_add_le hB (Str.Tn D n) (hTn_meas n) cg hcg0 (hTn n).2 (δ n) (hδ0 n) x a).trans
      (add_le_add (le_iSup (fun a => D.L (Str.Tn D n) x a) a) (le_of_eq ?_))
    rw [← hαδ n]
  have hTJ_le : ∀ x, D.T J x ≤ J x := fun x =>
    le_iInf fun m => (Str.T_mono D (fun y => iInf_le _ m) x).trans ((hTw m x).trans (hw_anti m x))
  have hJ_le_TJ : ∀ x, J x ≤ D.T J x := by
    intro x
    have hmax : ∀ n, ∃ a, ∀ a', D.L (w n) x a' ≤ D.L (w n) x a := by
      intro n
      obtain ⟨a, -, ha⟩ := UpperSemicontinuousOn.exists_isMaxOn Set.univ_nonempty isCompact_univ
        ((Str.usc_slice _ (hL _ (hwI n) (hw_usc n)) x).upperSemicontinuousOn Set.univ)
      exact ⟨a, fun a' => ha (Set.mem_univ a')⟩
    choose a ha using hmax
    have hkey : ∀ n, J x ≤ D.L (w n) x (a n) + ((δ (n + 1) * b x : ℝ) : EReal) := by
      intro n
      have h1 : Str.Tn D (n + 1) x ≤ D.L (w n) x (a n) :=
        (Str.T_mono D (fun y => le_add_of_nonneg_right
          (EReal.coe_nonneg.2 (mul_nonneg (hδ0 n) (hb0 y)))) x).trans (iSup_le fun a' => ha n a')
      exact (iInf_le _ (n + 1)).trans (add_le_add h1 le_rfl)
    obtain ⟨a', -, ha'⟩ := isCompact_univ.exists_clusterPt (f := map a atTop) (by simp)
    have hfreq := mapClusterPt_iff_frequently.1 ha'
    have hm : ∀ m, J x ≤ D.L (w m) x a' := by
      intro m
      by_contra hcon
      push Not at hcon
      obtain ⟨c, hc1, hc2⟩ := exists_between hcon
      obtain ⟨c', hc'1, hc'2⟩ := exists_between hc2
      have hcbot : c ≠ ⊥ := ne_bot_of_gt hc1
      have hctop : c ≠ ⊤ := ne_top_of_lt hc2
      have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'2
      have hc'bot : c' ≠ ⊥ := ne_bot_of_gt hc'1
      lift c to ℝ using ⟨hctop, hcbot⟩
      lift c' to ℝ using ⟨hc'top, hc'bot⟩
      have hcc : c < c' := EReal.coe_lt_coe_iff.1 hc'1
      have hsnb : {a | D.L (w m) x a < c} ∈ 𝓝 a' :=
        Str.usc_slice _ (hL _ (hwI m) (hw_usc m)) x a' c hc1
      have hlimδ : Tendsto (fun n => δ (n + 1) * b x) atTop (𝓝 0) := by
        have : Tendsto (fun n => cr * α ^ (n + 1) / (1 - α) * b x) atTop
            (𝓝 (cr * 0 / (1 - α) * b x)) :=
          ((((tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).comp
            (tendsto_add_atTop_nat 1)).const_mul cr).div_const _).mul_const _
        simpa using this
      have hδev : ∀ᶠ n in atTop, δ (n + 1) * b x < c' - c ∧ m ≤ n :=
        (hlimδ.eventually (gt_mem_nhds (by linarith))).and (eventually_ge_atTop m)
      obtain ⟨n, hn1, hn2, hn3⟩ := ((hfreq _ hsnb).and_eventually hδev).exists
      have hlt : J x < J x := by
        calc J x ≤ D.L (w n) x (a n) + ((δ (n + 1) * b x : ℝ) : EReal) := hkey n
          _ ≤ D.L (w m) x (a n) + ((δ (n + 1) * b x : ℝ) : EReal) :=
              add_le_add (Str.L_mono D (fun y => anti y hn3) x (a n)) le_rfl
          _ < (c : EReal) + ((c' - c : ℝ) : EReal) :=
              EReal.add_lt_add hn1 (EReal.coe_lt_coe_iff.2 hn2)
          _ = (c' : EReal) := by rw [← EReal.coe_add]; congr 1; ring
          _ < J x := hc'2
      exact lt_irrefl _ hlt
    have hlimL : Tendsto (fun m => D.L (w m) x a') atTop (𝓝 (D.L J x a')) := by
      have h0 : ∫⁻ z, (w 0 z ⊔ 0).toENNReal ∂(D.kern x a') < ⊤ :=
        lt_of_le_of_lt (Str.pos_lint_le hB (w 0) (cg + δ 0) (add_nonneg hcg0 (hδ0 0)) (hw_le 0) x a')
          ENNReal.ofReal_lt_top
      have hI := Str.ei_tendsto_antitone (D.kern x a') w hw_meas anti h0
      have hrew : D.rew x a' ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hB.rew_le x a')
      have hItop : erealIntegral (D.kern x a') J ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) ((Str.ei_le_pos _ J).trans
          (Str.coe_ofReal_le _ (by have := hb0 x; positivity)
            (Str.pos_lint_le hB J (δ 0) (hδ0 0) hJle x a')))
      exact (EReal.continuousAt_add (p := (D.rew x a', erealIntegral (D.kern x a') J))
        (Or.inl hrew) (Or.inr hItop)).tendsto.comp (tendsto_const_nhds.prodMk_nhds hI)
    exact (ge_of_tendsto' hlimL hm).trans (le_iSup (fun a => D.L J x a) a')
  have hJT : ∀ x, J x = D.T J x := fun x => le_antisymm (hJ_le_TJ x) (hTJ_le x)
  have hJn : ∀ n (π : ℕ → S → Act) x, D.J n π x ≤ Str.Tn D n x := by
    intro n
    induction n with
    | zero => intro π x; exact le_rfl
    | succ n ih =>
      intro π x
      exact (Str.L_mono D (fun y => ih _ y) x (π 0 x)).trans
        (le_iSup (fun a => D.L (Str.Tn D n) x a) (π 0 x))
  have hπ : ∀ (π : ℕ → S → Act) x, D.Jinf π x ≤ J x := by
    intro π x
    refine le_iInf fun m => limsup_le_of_le (by isBoundedDefault)
      (eventually_atTop.2 ⟨m, fun n hn => (hJn n π x).trans ?_⟩)
    exact (le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg (hδ0 n) (hb0 x)))).trans
      (anti x hn)
  obtain ⟨f, hfF, hf⟩ := hsel (fun p => D.L J p.1 p.2) (hL J hJ hJusc)
  have hfL : ∀ x, D.L J x (f x) = J x := fun x => (hf x).trans (hJT x).symm
  exact ⟨J, hJ, hJusc, hJT, hπ, f, hfF, hfL, fun x => le_antisymm (hπ _ x)
    (hB.le_Jinf_of_le_L J hJ.1 (δ 0) hJle f (hFmeas f hfF) (fun y => (hfL y).ge) x)⟩
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
open scoped ENNReal
namespace BauerleRiederMDP.PDMDP.PD.Oc
theorem erealIntegral_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → EReal) :
    erealIntegral μ v = (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) -
      (↑(∫⁻ x, ((-v x) ⊔ 0).toENNReal ∂μ) : EReal) := rfl
theorem pos_coe_real (a : ℝ) : ((a : EReal) ⊔ 0).toENNReal = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right (by exact_mod_cast h)]; simp [ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left (by exact_mod_cast h)]; rfl
theorem neg_coe_real (a : ℝ) : ((-(a : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-a) := by
  rw [← EReal.coe_neg]; exact pos_coe_real _
theorem ereal_sub_eq_of_add_eq {a b c d : ℝ≥0∞} (h : a + b = c + d) (hc : c ≠ ⊤) (hac : a ≤ c) :
    (a : EReal) - d = c - b := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hc hac
  by_cases hb : b = ⊤
  · have hd : d = ⊤ := by
      subst hb
      rw [add_top] at h
      exact (ENNReal.add_eq_top.1 h.symm).resolve_left hc
    subst hb hd
    simp [EReal.coe_ennreal_top, EReal.sub_top]
  · have hd : d ≠ ⊤ := by
      intro hd; subst hd; rw [add_top] at h
      exact (ENNReal.add_eq_top.1 h).elim ha hb
    lift a to NNReal using ha
    lift b to NNReal using hb
    lift c to NNReal using hc
    lift d to NNReal using hd
    have h' : (a : ℝ) + b = c + d := by exact_mod_cast h
    simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
    rw [EReal.coe_eq_coe_iff]
    linarith
theorem erealIntegral_sub {X : Type*} [MeasurableSpace X] (μ : Measure X) (P N : X → ℝ≥0∞)
    (hP : Measurable P) (hN : Measurable N) (hPfin : ∫⁻ x, P x ∂μ ≠ ⊤) :
    erealIntegral μ (fun x => (P x : EReal) - (N x : EReal)) =
      (↑(∫⁻ x, P x ∂μ) : EReal) - (↑(∫⁻ x, N x ∂μ) : EReal) := by
  rw [erealIntegral_def]
  have hfin : ∀ᵐ x ∂μ, P x < ⊤ := ae_lt_top hP hPfin
  have hpt : ∀ x, P x < ⊤ →
      (((P x : EReal) - N x) ⊔ 0).toENNReal + N x =
        P x + ((-((P x : EReal) - N x)) ⊔ 0).toENNReal := by
    intro x hx
    by_cases hN : N x = ⊤
    · rw [hN]; simp [EReal.coe_ennreal_top, EReal.sub_top]
    · lift P x to NNReal using hx.ne with p
      lift N x to NNReal using hN with n
      simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_neg, pos_coe_real]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
      have hp : (0 : ℝ) ≤ p := p.2
      have hn : (0 : ℝ) ≤ n := n.2
      rcases le_total (p : ℝ) n with h | h
      · rw [ENNReal.ofReal_of_nonpos (by linarith : (p : ℝ) - n ≤ 0), zero_add,
          ← ENNReal.ofReal_add hp (by linarith : 0 ≤ -((p : ℝ) - n))]
        congr 1; ring
      · rw [ENNReal.ofReal_of_nonpos (by linarith : -((p : ℝ) - n) ≤ 0), add_zero,
          ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ p - n) hn]
        congr 1; ring
  have hint : ∫⁻ x, (((P x : EReal) - N x) ⊔ 0).toENNReal ∂μ + ∫⁻ x, N x ∂μ =
      ∫⁻ x, P x ∂μ + ∫⁻ x, ((-((P x : EReal) - N x)) ⊔ 0).toENNReal ∂μ := by
    rw [← lintegral_add_right _ hN, ← lintegral_add_left hP]
    exact lintegral_congr_ae (hfin.mono fun x hx => hpt x hx)
  refine ereal_sub_eq_of_add_eq hint hPfin (lintegral_mono fun x => ?_)
  calc (((P x : EReal) - N x) ⊔ 0).toENNReal ≤ ((P x : EReal)).toENNReal := by
        apply EReal.toENNReal_le_toENNReal
        refine max_le ?_ (by positivity)
        have : (0 : EReal) ≤ N x := by positivity
        calc (P x : EReal) - N x ≤ (P x : EReal) - 0 := EReal.sub_le_sub le_rfl this
          _ = P x := by simp
    _ = P x := EReal.toENNReal_coe
theorem ereal_sub_add_sub {a b c d : ℝ≥0∞} (ha : a ≠ ⊤) (hc : c ≠ ⊤) :
    ((a : EReal) - b) + ((c : EReal) - d) = ((a + c : ℝ≥0∞) : EReal) - ((b + d : ℝ≥0∞) : EReal) := by
  by_cases hb : b = ⊤
  · subst hb
    lift a to NNReal using ha
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real]
  by_cases hd : d = ⊤
  · subst hd
    lift a to NNReal using ha
    lift c to NNReal using hc
    lift b to NNReal using hb
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  lift d to NNReal using hd
  simp only [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add,
    NNReal.coe_add, EReal.coe_eq_coe_iff]
  ring
theorem ereal_mul_sub {l : ℝ} (hl : 0 < l) {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    (l : EReal) * ((a : EReal) - b) =
      ((ENNReal.ofReal l * a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal l * b : ℝ≥0∞) : EReal) := by
  lift a to NNReal using ha
  by_cases hb : b = ⊤
  · subst hb
    rw [ENNReal.mul_top (by simpa using hl)]
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
      EReal.coe_mul_bot_of_pos hl]
  lift b to NNReal using hb
  rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hl.le]
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal]
  have h1 : (0 : ℝ) ≤ a := a.2
  have h2 : (0 : ℝ) ≤ b := b.2
  rw [max_eq_left h1, max_eq_left h2, max_eq_left (by positivity), max_eq_left (by positivity),
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  ring
theorem erealIntegral_le_pos {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → EReal) :
    erealIntegral μ v ≤ (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) := by
  rw [erealIntegral_def]
  have : (0 : EReal) ≤ (↑(∫⁻ x, ((-v x) ⊔ 0).toENNReal ∂μ) : EReal) := by positivity
  calc _ ≤ (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) - 0 := EReal.sub_le_sub le_rfl this
    _ = _ := by simp
theorem coe_real_eq_sub (a : ℝ) :
    (a : EReal) = ((ENNReal.ofReal a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (-a) : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
theorem pos_le_ofReal {a : EReal} {r : ℝ} (h : a ≤ (r : EReal)) :
    (a ⊔ 0).toENNReal ≤ ENNReal.ofReal r := by
  rw [← pos_coe_real]
  exact EReal.toENNReal_le_toENNReal (max_le_max h le_rfl)
theorem measurable_pos {X : Type*} [MeasurableSpace X] {v : X → EReal} (hv : Measurable v) :
    Measurable fun x => (v x ⊔ 0).toENNReal :=
  (hv.max measurable_const).ereal_toENNReal
theorem measurable_neg' {X : Type*} [MeasurableSpace X] {v : X → EReal} (hv : Measurable v) :
    Measurable fun x => ((-v x) ⊔ 0).toENNReal :=
  (hv.neg.max measurable_const).ereal_toENNReal
end BauerleRiederMDP.PDMDP.PD.Oc
namespace BauerleRiederMDP.PDMDP.PD
variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
noncomputable def Gv (M : JumpModel E U) (v : E → EReal) (p : E × U) : EReal :=
  ((M.r p : ℝ) : EReal) + (M.lam : EReal) * erealIntegral (M.Q p) v
theorem jumpObjective_eq_Gv (M : JumpModel E U) (x : E) (u : U) :
    M.jumpObjective x u = Gv M M.JinfRelaxed (x, u) := rfl
noncomputable def timeMeas (M : JumpModel E U) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t =>
    ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t))
namespace Oc
instance isFiniteMeasure_timeMeas (M : JumpModel E U) : IsFiniteMeasure (timeMeas M) := by
  unfold timeMeas
  exact isFiniteMeasure_withDensity_ofReal
    (exp_neg_integrableOn_Ioi 0 (add_pos_of_nonneg_of_pos M.β_nonneg M.lam_pos)).hasFiniteIntegral
theorem occupation_eq (M : JumpModel E U) (x : E) (α : RelaxedControl U) :
    M.occupation x α = (timeMeas M ⊗ₘ α.1).map fun p => (M.flow α x p.1, p.2) := rfl
theorem measurable_flowPair (M : JumpModel E U) (x : E) (α : RelaxedControl U) :
    Measurable fun p : ℝ × U => (M.flow α x p.1, p.2) :=
  ((M.flow_continuous α x).measurable.comp measurable_fst).prodMk measurable_snd
theorem lintegral_occupation (M : JumpModel E U) (x : E) (α : RelaxedControl U)
    {f : E × U → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(M.occupation x α) =
      ∫⁻ t, ∫⁻ u, f (M.flow α x t, u) ∂(α.1 t) ∂(timeMeas M) := by
  haveI := α.2
  rw [occupation_eq, lintegral_map hf (measurable_flowPair M x α),
    Measure.lintegral_compProd (f := fun p : ℝ × U => f (M.flow α x p.1, p.2))
      (hf.comp (measurable_flowPair M x α))]
theorem lintegral_timeMeas (M : JumpModel E U) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(timeMeas M) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) * f t := by
  unfold timeMeas
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl
theorem lintegral_b_flow_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ t, ENNReal.ofReal (b (M.flow α x t)) ∂(timeMeas M) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cφ / M.lam, div_nonneg hcφ M.lam_pos.le, fun x α => ?_⟩
  have hm : Measurable fun t => ENNReal.ofReal (b (M.flow α x t)) :=
    (hbm.comp (M.flow_continuous α x).measurable).ennreal_ofReal
  rw [lintegral_timeMeas M hm]
  have h := hφ x α
  have e : (fun t => ENNReal.ofReal (Real.exp (-(M.lam + M.β) * t) * b (M.flow α x t))) =
      fun t => ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) * ENNReal.ofReal (b (M.flow α x t)) := by
    funext t
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, add_comm M.lam M.β]
  rw [e] at h
  have hl : ENNReal.ofReal M.lam ≠ 0 := by simpa using M.lam_pos
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos M.lam_pos, ENNReal.le_div_iff_mul_le
    (Or.inl hl) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h
theorem lintegral_b_occ_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x α) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨C, hC, h⟩ := lintegral_b_flow_le M b hb
  refine ⟨C, hC, fun x α => ?_⟩
  haveI := α.2
  rw [lintegral_occupation M x α (f := fun p => ENNReal.ofReal (b p.1))
    (hb.1.comp measurable_fst).ennreal_ofReal]
  simpa using h x α
theorem lintegral_b_bind_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ z, ENNReal.ofReal (b z) ∂((M.occupation x α).bind M.Q) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨C, hC, h⟩ := lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cQ * C, mul_nonneg hcQ hC, fun x α => ?_⟩
  rw [Measure.lintegral_bind M.Q.measurable.aemeasurable hbm.ennreal_ofReal.aemeasurable]
  calc ∫⁻ p, ∫⁻ z, ENNReal.ofReal (b z) ∂(M.Q p) ∂(M.occupation x α)
      ≤ ∫⁻ p, ENNReal.ofReal cQ * ENNReal.ofReal (b p.1) ∂(M.occupation x α) := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_mul hcQ]
        exact hQ p.1 p.2
    _ = ENNReal.ofReal cQ * ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x α) :=
        lintegral_const_mul _ (hbm.comp measurable_fst).ennreal_ofReal
    _ ≤ ENNReal.ofReal cQ * ENNReal.ofReal (C * b x) := by gcongr; exact h x α
    _ = ENNReal.ofReal (cQ * C * b x) := by rw [← ENNReal.ofReal_mul hcQ, mul_assoc]
end Oc
theorem stageBounds_relaxed (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (hα : M.relaxedStage.alphaB b < 1) : ∃ cr α : ℝ, StageBounds M.relaxedStage b cr α := by
  obtain ⟨C, hC, hocc⟩ := Oc.lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  set A := M.relaxedStage.alphaB b with hAdef
  have hAtop : A ≠ ⊤ := ne_top_of_lt (hα.trans ENNReal.one_lt_top)
  refine ⟨cr * C, A.toReal, ⟨hbm, hb0, mul_nonneg hcr hC, ENNReal.toReal_nonneg, ?_, ?_, ?_, ?_⟩⟩
  · have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hα
    simpa using this
  · intro x a
    refine (Oc.erealIntegral_le_pos _ _).trans ?_
    have h1 : ∫⁻ p, (((M.r p : ℝ) : EReal) ⊔ 0).toENNReal ∂(M.occupation x a) ≤
        ENNReal.ofReal (cr * C * b x) := by
      simp only [Oc.pos_coe_real]
      calc ∫⁻ p, ENNReal.ofReal (M.r p) ∂(M.occupation x a)
          ≤ ∫⁻ p, ENNReal.ofReal cr * ENNReal.ofReal (b p.1) ∂(M.occupation x a) :=
            lintegral_mono fun p => by
              rw [← ENNReal.ofReal_mul hcr]
              exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hr p.1 p.2))
        _ = ENNReal.ofReal cr * ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x a) :=
            lintegral_const_mul _ (hbm.comp measurable_fst).ennreal_ofReal
        _ ≤ ENNReal.ofReal cr * ENNReal.ofReal (C * b x) := by gcongr; exact hocc x a
        _ = _ := by rw [← ENNReal.ofReal_mul hcr, mul_assoc]
    calc _ ≤ ((ENNReal.ofReal (cr * C * b x) : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 h1
      _ = _ := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hb0 x; positivity)]
  · intro x a
    have hq : (∫⁻ z, ENNReal.ofReal (b z) ∂(M.relaxedStage.kern x a)) / ENNReal.ofReal (b x) ≤ A :=
      le_iSup₂ (f := fun x a => (∫⁻ z, ENNReal.ofReal (b z) ∂(M.relaxedStage.kern x a)) /
        ENNReal.ofReal (b x)) x a
    rw [ENNReal.div_le_iff_le_mul (Or.inr hAtop) (Or.inl ENNReal.ofReal_ne_top)] at hq
    refine hq.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAtop]
  · intro x a
    haveI := a.2
    have hfin : IsFiniteMeasure (M.occupation x a) := by
      rw [Oc.occupation_eq]; infer_instance
    refine ⟨?_⟩
    show (ENNReal.ofReal M.lam • (M.occupation x a).bind M.Q) Set.univ < ⊤
    rw [Measure.smul_apply, Measure.bind_apply MeasurableSet.univ M.Q.measurable.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem Gv_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) (v : E → EReal)
    (cv : ℝ) (hcv : 0 ≤ cv) (hvle : ∀ x, v x ≤ ((cv * b x : ℝ) : EReal)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p, Gv M v p ≤ ((c * b p.1 : ℝ) : EReal) := by
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cr + M.lam * (cv * cQ), by have := M.lam_pos; positivity, fun p => ?_⟩
  have h1 : ((M.r p : ℝ) : EReal) ≤ ((cr * b p.1 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 ((le_max_left _ _).trans (hr p.1 p.2))
  have h2 : erealIntegral (M.Q p) v ≤ ((cv * cQ * b p.1 : ℝ) : EReal) := by
    refine (Oc.erealIntegral_le_pos _ _).trans ?_
    have : ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) ≤ ENNReal.ofReal (cv * cQ * b p.1) := by
      calc _ ≤ ∫⁻ z, ENNReal.ofReal cv * ENNReal.ofReal (b z) ∂(M.Q p) :=
            lintegral_mono fun z => by
              rw [← ENNReal.ofReal_mul hcv]; exact Oc.pos_le_ofReal (hvle z)
        _ = ENNReal.ofReal cv * ∫⁻ z, ENNReal.ofReal (b z) ∂(M.Q p) :=
            lintegral_const_mul _ hbm.ennreal_ofReal
        _ ≤ ENNReal.ofReal cv * ENNReal.ofReal (cQ * b p.1) := by gcongr; exact hQ p.1 p.2
        _ = _ := by rw [← ENNReal.ofReal_mul hcv, mul_assoc]
    calc _ ≤ ((ENNReal.ofReal (cv * cQ * b p.1) : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 this
      _ = _ := by rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hb0 p.1; positivity)]
  have h3 : (M.lam : EReal) * erealIntegral (M.Q p) v ≤
      ((M.lam * (cv * cQ * b p.1) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h2 (by exact_mod_cast M.lam_pos.le)
  calc Gv M v p ≤ ((cr * b p.1 : ℝ) : EReal) + ((M.lam * (cv * cQ * b p.1) : ℝ) : EReal) :=
        add_le_add h1 h3
    _ = _ := by rw [← EReal.coe_add]; congr 1; ring
theorem measurable_Gv (M : JumpModel E U) (v : E → EReal) (hv : Measurable v) :
    Measurable (Gv M v) := by
  have hI : Measurable fun p => erealIntegral (M.Q p) v := by
    simp only [MDPFinance.PDMDP.erealIntegral]
    exact (measurable_coe_ennreal_ereal.comp ((Oc.measurable_pos hv).lintegral_kernel)).add
      (measurable_coe_ennreal_ereal.comp ((Oc.measurable_neg' hv).lintegral_kernel)).neg
  exact (measurable_coe_real_ereal.comp M.r_measurable).add (hI.const_mul _)
theorem usc_Gv [TopologicalSpace U] (M : JumpModel E U) (b : E → ℝ)
    (hcc : M.ContinuityCompactness b) (v : E → EReal) (hv : v ∈ IBbPlus b)
    (hvu : UpperSemicontinuous v) : UpperSemicontinuous (Gv M v) := by
  have h1 : UpperSemicontinuous fun p => ((M.r p : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp_upperSemicontinuous hcc.r_usc
      (fun a b h => EReal.coe_le_coe_iff.2 h)
  have hne0 : (M.lam : EReal) ≠ 0 := by exact_mod_cast M.lam_pos.ne'
  have hmulc : Continuous fun y : EReal => (M.lam : EReal) * y :=
    continuous_iff_continuousAt.2 fun y =>
      (EReal.continuousAt_mul (p := ((M.lam : EReal), y)) (Or.inl hne0) (Or.inl hne0)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have h2 : UpperSemicontinuous fun p => (M.lam : EReal) * erealIntegral (M.Q p) v :=
    hmulc.comp_upperSemicontinuous (hcc.Q_usc v hv hvu)
      (fun a b h => mul_le_mul_of_nonneg_left h (by exact_mod_cast M.lam_pos.le))
  exact h1.add' h2 fun p => EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
    (Or.inl (EReal.coe_ne_bot _))
theorem L_eq_occ (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) (v : E → EReal)
    (hv : Measurable v) (cv : ℝ) (hvle : ∀ x, v x ≤ ((cv * b x : ℝ) : EReal)) (x : E)
    (α : RelaxedControl U) :
    M.relaxedStage.L v x α = erealIntegral (M.occupation x α) (Gv M v) := by
  haveI := α.2
  obtain ⟨Cb, hCb, hbind⟩ := Oc.lintegral_b_bind_le M b hb
  obtain ⟨Co, hCo, hocc⟩ := Oc.lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  set occ := M.occupation x α with hoccdef
  set cv' := max cv 0
  have hcv' : 0 ≤ cv' := le_max_right _ _
  have hposv : ∀ z, (v z ⊔ 0).toENNReal ≤ ENNReal.ofReal cv' * ENNReal.ofReal (b z) := fun z => by
    rw [← ENNReal.ofReal_mul hcv']
    exact (Oc.pos_le_ofReal (hvle z)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb0 z)))
  have hQfin : ∀ p, ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) ≠ ⊤ := fun p => by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hposv)
    rw [lintegral_const_mul _ hbm.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQ p.1 p.2))
  set PQ := fun p => ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) with hPQ
  set NQ := fun p => ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(M.Q p) with hNQ
  have hG : Gv M v = fun p => ((ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p : ℝ≥0∞) : EReal)
      - ((ENNReal.ofReal (-M.r p) + ENNReal.ofReal M.lam * NQ p : ℝ≥0∞) : EReal) := by
    funext p
    unfold Gv
    rw [Oc.erealIntegral_def, Oc.coe_real_eq_sub (M.r p), Oc.ereal_mul_sub M.lam_pos (hQfin p),
      Oc.ereal_sub_add_sub ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQfin p))]
  have hPQm : Measurable PQ := (Oc.measurable_pos hv).lintegral_kernel
  have hNQm : Measurable NQ := (Oc.measurable_neg' hv).lintegral_kernel
  have hrm := M.r_measurable
  have hR : ∫⁻ p, ENNReal.ofReal (M.r p) ∂occ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun p =>
      (?_ : ENNReal.ofReal (M.r p) ≤ ENNReal.ofReal cr * ENNReal.ofReal (b p.1)))
    · rw [lintegral_const_mul (f := fun p : E × U => ENNReal.ofReal (b p.1)) _
        (hbm.comp measurable_fst).ennreal_ofReal]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hocc x α))
    · rw [← ENNReal.ofReal_mul hcr]
      exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hr p.1 p.2))
  have hV : ∫⁻ p, PQ p ∂occ = ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) :=
    (Measure.lintegral_bind M.Q.measurable.aemeasurable (Oc.measurable_pos hv).aemeasurable).symm
  have hVn : ∫⁻ p, NQ p ∂occ = ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(occ.bind M.Q) :=
    (Measure.lintegral_bind M.Q.measurable.aemeasurable (Oc.measurable_neg' hv).aemeasurable).symm
  have hVfin : ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hposv)
    rw [lintegral_const_mul _ hbm.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbind x α))
  have hfin : ∫⁻ p, (ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p) ∂occ ≠ ⊤ := by
    rw [lintegral_add_left hrm.ennreal_ofReal, lintegral_const_mul _ hPQm, hV]
    exact ENNReal.add_ne_top.2 ⟨hR, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩
  have hPm : Measurable fun p => ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p :=
    hrm.ennreal_ofReal.add (hPQm.const_mul _)
  have hNm : Measurable fun p => ENNReal.ofReal (-M.r p) + ENNReal.ofReal M.lam * NQ p :=
    (hrm.neg.ennreal_ofReal).add (hNQm.const_mul _)
  rw [hG, Oc.erealIntegral_sub occ _ _ hPm hNm hfin]
  have hrnm : Measurable fun p => ENNReal.ofReal (-M.r p) := hrm.neg.ennreal_ofReal
  rw [lintegral_add_left hrm.ennreal_ofReal, lintegral_add_left hrnm,
    lintegral_const_mul _ hPQm, lintegral_const_mul _ hNQm, hV, hVn]
  have hrew : M.relaxedStage.rew x α =
      ((∫⁻ p, ENNReal.ofReal (M.r p) ∂occ : ℝ≥0∞) : EReal) -
        ((∫⁻ p, ENNReal.ofReal (-M.r p) ∂occ : ℝ≥0∞) : EReal) := by
    show erealIntegral occ _ = _
    rw [Oc.erealIntegral_def]
    simp only [Oc.pos_coe_real, Oc.neg_coe_real]
  have hkern : erealIntegral (M.relaxedStage.kern x α) v =
      ((ENNReal.ofReal M.lam * ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) : ℝ≥0∞) : EReal) -
        ((ENNReal.ofReal M.lam * ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(occ.bind M.Q) : ℝ≥0∞) : EReal) := by
    show erealIntegral (ENNReal.ofReal M.lam • occ.bind M.Q) v = _
    rw [Oc.erealIntegral_def, lintegral_smul_measure, lintegral_smul_measure]
    rfl
  show M.relaxedStage.rew x α + erealIntegral (M.relaxedStage.kern x α) v = _
  rw [hrew, hkern, Oc.ereal_sub_add_sub hR (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin)]
theorem erealIntegral_occupation (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (G : E × U → EReal) (hG : Measurable G) (c : ℝ)
    (hGle : ∀ p, G p ≤ ((c * b p.1 : ℝ) : EReal)) (x : E) (α : RelaxedControl U) :
    erealIntegral (M.occupation x α) G =
      erealIntegral (timeMeas M) fun t => erealIntegral (α.1 t) fun u => G (M.flow α x t, u) := by
  haveI := α.2
  obtain ⟨C, hC, hfl⟩ := Oc.lintegral_b_flow_le M b hb
  have hbm := hb.1
  have hb0 := hb.2.1
  set c' := max c 0
  have hc' : 0 ≤ c' := le_max_right _ _
  have hpos : ∀ p, (G p ⊔ 0).toENNReal ≤ ENNReal.ofReal c' * ENNReal.ofReal (b p.1) := fun p => by
    rw [← ENNReal.ofReal_mul hc']
    exact (Oc.pos_le_ofReal (hGle p)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb0 p.1)))
  have hpm := Oc.measurable_pos hG
  have hnm := Oc.measurable_neg' hG
  have hfp := Oc.measurable_flowPair M x α
  rw [Oc.erealIntegral_def, Oc.lintegral_occupation M x α hpm, Oc.lintegral_occupation M x α hnm]
  have e : (fun t => erealIntegral (α.1 t) fun u => G (M.flow α x t, u)) = fun t =>
      ((∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) : ℝ≥0∞) : EReal) -
        ((∫⁻ u, ((-G (M.flow α x t, u)) ⊔ 0).toENNReal ∂(α.1 t) : ℝ≥0∞) : EReal) := rfl
  have hPm : Measurable fun t => ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) :=
    Measurable.lintegral_kernel_prod_right' (κ := α.1)
      (f := fun q : ℝ × U => (G (M.flow α x q.1, q.2) ⊔ 0).toENNReal) (hpm.comp hfp)
  have hNm : Measurable fun t => ∫⁻ u, ((-G (M.flow α x t, u)) ⊔ 0).toENNReal ∂(α.1 t) :=
    Measurable.lintegral_kernel_prod_right' (κ := α.1)
      (f := fun q : ℝ × U => ((-G (M.flow α x q.1, q.2)) ⊔ 0).toENNReal) (hnm.comp hfp)
  have hfin : ∫⁻ t, ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) ∂(timeMeas M) ≠ ⊤ := by
    have hm : Measurable fun t => ENNReal.ofReal (b (M.flow α x t)) :=
      (hbm.comp (M.flow_continuous α x).measurable).ennreal_ofReal
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun t =>
      (?_ : ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) ≤
        ENNReal.ofReal c' * ENNReal.ofReal (b (M.flow α x t))))
    · rw [lintegral_const_mul _ hm]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfl x α))
    · calc _ ≤ ∫⁻ u, ENNReal.ofReal c' * ENNReal.ofReal (b (M.flow α x t)) ∂(α.1 t) :=
            lintegral_mono fun u => hpos _
        _ = _ := by simp [lintegral_const, measure_univ]
  rw [e, Oc.erealIntegral_sub _ _ _ hPm hNm hfin]
theorem measurable_L_rule (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (f : RelaxedDecisionRule E U)
    (hflow : Measurable fun p : E × ℝ => M.flow (f.control p.1) p.1 p.2)
    (w : E → EReal) (hw : Measurable w) :
    Measurable fun x => M.relaxedStage.L w x (f.control x) := by
  have hocc : ∀ h : E × U → ℝ≥0∞, Measurable h →
      Measurable fun x => ∫⁻ p, h p ∂(M.occupation x (f.control x)) := by
    intro h hh
    have e : ∀ x, ∫⁻ p, h p ∂(M.occupation x (f.control x)) =
        ∫⁻ t, ∫⁻ u, h (M.flow (f.control x) x t, u) ∂(f.1 (t, x)) ∂(timeMeas M) := fun x => by
      rw [Oc.lintegral_occupation M x (f.control x) hh]
      rfl
    simp_rw [e]
    have hF : Measurable fun q : E × ℝ =>
        ∫⁻ u, h (M.flow (f.control q.1) q.1 q.2, u) ∂(f.1 (q.2, q.1)) := by
      haveI := f.2
      have := Measurable.lintegral_kernel_prod_right'
        (κ := f.1.comap (fun q : E × ℝ => (q.2, q.1)) (measurable_snd.prodMk measurable_fst))
        (f := fun r : (E × ℝ) × U => h (M.flow (f.control r.1.1) r.1.1 r.1.2, r.2))
        (hh.comp ((hflow.comp measurable_fst).prodMk measurable_snd))
      simpa [Kernel.comap_apply] using this
    exact hF.lintegral_prod_right'
  have hbnd : ∀ g : E → ℝ≥0∞, Measurable g →
      Measurable fun x => ∫⁻ z, g z ∂((M.occupation x (f.control x)).bind M.Q) := fun g hg => by
    simp_rw [Measure.lintegral_bind M.Q.measurable.aemeasurable hg.aemeasurable]
    exact hocc _ hg.lintegral_kernel
  have hr : Measurable fun p : E × U => ((M.r p : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp M.r_measurable
  show Measurable fun x => erealIntegral (M.occupation x (f.control x))
      (fun p => ((M.r p : ℝ) : EReal)) +
    erealIntegral (ENNReal.ofReal M.lam • (M.occupation x (f.control x)).bind M.Q) w
  simp only [MDPFinance.PDMDP.erealIntegral, lintegral_smul_measure]
  refine Measurable.add (Measurable.add ?_ ?_) (Measurable.add ?_ ?_)
  · exact measurable_coe_ennreal_ereal.comp (hocc _ (Oc.measurable_pos hr))
  · exact (measurable_coe_ennreal_ereal.comp (hocc _ (Oc.measurable_neg' hr))).neg
  · exact measurable_coe_ennreal_ereal.comp ((hbnd _ (Oc.measurable_pos hw)).const_mul _)
  · exact (measurable_coe_ennreal_ereal.comp ((hbnd _ (Oc.measurable_neg' hw)).const_mul _)).neg
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
namespace BauerleRiederMDP.PDMDP.PD
theorem main_8_2_7' {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] (ι : U → V)
    (M : Model E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hα : M.relaxedStage.alphaB b < 1)
    (hcc : M.ContinuityCompactness b)
    (hcase : M.UncontrolledFlow ∨ M.ConvexLinearConcave ι) :
    ∃ f : DecisionRule E U, (∀ x, M.Vpi (fun _ => f) x = M.Vinf x) ∧
      (∀ x, M.Vinf x = M.Jinf x) ∧ (∀ x, M.Jinf x = M.JinfRelaxed x) ∧
      (∀ x, M.Vinf x = M.stage.T M.Vinf x) ∧
      ∀ x, M.Vinf x = M.relaxedStage.T M.Vinf x := by
  obtain ⟨⟨hJ, hJu, hJT⟩, -⟩ := BauerleRiederMDP.PDMDP.theorem_8_2_6 M b hb_cont hb hα hcc
  set J := M.JinfRelaxed with hJdef
  have hcU := hcc.compact
  obtain ⟨frel, hfrel⟩ := relaxed_selection (S := E)
    (fun p : E × RelaxedControl U => M.relaxedStage.L J p.1 p.2)
    (usc_relaxed_L M.toJumpModel b hb_cont hb hcc J hJ hJu)
  have hfrelL : ∀ x, M.relaxedStage.L J x (frel.control x) = J x := fun x =>
    (hfrel x).trans (hJT x).symm
  obtain ⟨f, hf⟩ : ∃ f : DecisionRule E U, ∀ x, J x ≤ M.relaxedStage.L J x (f.control x).toRelaxed := by
    rcases hcase with hunc | hconv
    · exact uncontrolled_maximizer M b hb_cont hb hcc hunc J hJ hJu hJT
    · exact convex_maximizer ι M b hb_cont hb hcc hconv J hJ hJu (fun x => rfl) frel
        (fun x => (hfrelL x).ge)
  obtain ⟨cr, α, hB⟩ := stageBounds_relaxed M.toJumpModel b hb hα
  obtain ⟨cv, -, hcv⟩ := hJ.2.2
  have hJle : ∀ x, J x ≤ ((cv * b x : ℝ) : EReal) := fun x => le_trans le_sup_left (hcv x)
  have hver : ∀ x, J x ≤ M.relaxedStage.Jinf (fun _ => f.toRelaxed.control) x := by
    refine hB.le_Jinf_of_le_L J hJ.1 cv hJle f.toRelaxed.control ?_ ?_
    · intro w hw
      refine measurable_L_rule M.toJumpModel b hb f.toRelaxed ?_ w hw
      have := M.toJumpModel.measurable_flow_rule f
      simpa only [DecisionRule.toRelaxed_control] using this
    · intro x
      rw [DecisionRule.toRelaxed_control]
      exact hf x
  have hstage_f : ∀ x, M.stage.Jinf (fun _ => f.control) x =
      M.relaxedStage.Jinf (fun _ => f.toRelaxed.control) x := by
    intro x
    rw [stage_Jinf_eq]
    have e : (fun (_ : ℕ) (y : E) => (f.control y).toRelaxed) = fun _ => f.toRelaxed.control := by
      funext k y
      exact (DecisionRule.toRelaxed_control f y).symm
    rw [e]
  have hJinf_le : ∀ x, M.Jinf x ≤ J x := by
    intro x
    refine iSup_le fun π => ?_
    rw [stage_Jinf_eq]
    have e : (fun k y => ((π k).control y).toRelaxed) = fun n => (π n).toRelaxed.control := by
      funext k y
      rw [DecisionRule.toRelaxed_control]
    rw [e]
    exact le_iSup (fun π : ℕ → RelaxedDecisionRule E U =>
      M.relaxedStage.Jinf (fun n => (π n).control) x) (fun n => (π n).toRelaxed)
  have hf_le_Jinf : ∀ x, M.stage.Jinf (fun _ => f.control) x ≤ M.Jinf x := fun x =>
    le_iSup (fun π : ℕ → DecisionRule E U => M.stage.Jinf (fun n => (π n).control) x) (fun _ => f)
  have hJinf : ∀ x, M.Jinf x = J x := fun x =>
    le_antisymm (hJinf_le x) ((hver x).trans ((hstage_f x).symm.le.trans (hf_le_Jinf x)))
  have hfJ : ∀ x, M.stage.Jinf (fun _ => f.control) x = J x := fun x =>
    le_antisymm ((hf_le_Jinf x).trans (hJinf x).le) ((hver x).trans (hstage_f x).symm.le)
  have hVpi : ∀ π x, M.Vpi π x = M.stage.Jinf (fun n => (π n).control) x := fun π x =>
    Vpi_eq_Jinf M.toJumpModel b hb hα π x
  have hVinf : ∀ x, M.Vinf x = M.Jinf x := by
    intro x
    simp only [JumpModel.Vinf, JumpModel.Jinf, hVpi]
  have hVJ : M.Vinf = J := funext fun x => (hVinf x).trans (hJinf x)
  refine ⟨f, fun x => ?_, hVinf, hJinf, fun x => ?_, fun x => ?_⟩
  · rw [hVpi, hfJ, hVJ]
  · rw [hVJ]
    apply le_antisymm
    · exact (hf x).trans (le_iSup (fun α : ControlFn U => M.stage.L J x α) (f.control x))
    · rw [hJT x]
      refine iSup_le fun α => ?_
      rw [stage_L_eq]
      rw [← hJT x]
      exact (le_iSup (fun β => M.relaxedStage.L J x β) α.toRelaxed).trans (hJT x).symm.le
  · rw [hVJ]
    exact hJT x
end BauerleRiederMDP.PDMDP.PD


open MeasureTheory ProbabilityTheory
open BauerleRiederMDP.PDMDP
open MDPFinance.PDMDP (IBbPlus)

theorem solution {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] (ι : U → V)
    (M : Model E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hα : M.relaxedStage.alphaB b < 1)
    (hcc : M.ContinuityCompactness b)
    (hcase : M.UncontrolledFlow ∨ M.ConvexLinearConcave ι) :
    ∃ f : DecisionRule E U, (∀ x, M.Vpi (fun _ => f) x = M.Vinf x) ∧
      (∀ x, M.Vinf x = M.Jinf x) ∧ (∀ x, M.Jinf x = M.JinfRelaxed x) ∧
      (∀ x, M.Vinf x = M.stage.T M.Vinf x) ∧
      ∀ x, M.Vinf x = M.relaxedStage.T M.Vinf x :=
  BauerleRiederMDP.PDMDP.PD.main_8_2_7' ι M b hb_cont hb hα hcc hcase
