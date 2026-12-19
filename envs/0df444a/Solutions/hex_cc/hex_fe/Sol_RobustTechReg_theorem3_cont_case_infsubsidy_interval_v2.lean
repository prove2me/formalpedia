-- Prove2me | solution 1 for RobustTechReg.theorem3_cont_case_infsubsidy_interval_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:09:09.031131+00:00
-- url     : https://prove2.me/submissions/0a409896-5e3d-4ef2-a18b-05b9765c1674

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
import Theorems.hex_a0.hex_ea.Thm_RobustTechReg_debut_ae_measurableSet
import Theorems.hex_58.hex_1c.Thm_RobustTechReg_isRightContinuous_mathlib
import Theorems.hex_fa.hex_33.Thm_RobustTechReg_stopLevel_ae_modification
import Theorems.hex_f1.hex_20.Thm_RobustTechReg_theorem3_cont_case_reach_interval_v2
import Theorems.hex_6f.hex_76.Thm_RobustTechReg_theorem3_cont_case_top_interval_v2
import Theorems.hex_c9.hex_79.Thm_RobustTechReg_theorem3_cont_case_interval_v2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}

lemma lvl_le_iff (a b : L.Lvl) : a ≤ b ↔ (a : ℝ) ≤ (b : ℝ) := Iff.rfl
lemma lvl_lt_iff (a b : L.Lvl) : a < b ↔ (a : ℝ) < (b : ℝ) := Iff.rfl

lemma bddBelow_carrier (L : TechSpace) : BddBelow L.carrier := L.isCompact.bddBelow
lemma bddAbove_carrier (L : TechSpace) : BddAbove L.carrier := L.isCompact.bddAbove

lemma bot_le' (l : L.Lvl) : L.bot ≤ l := by
  rw [lvl_le_iff]; exact csInf_le (bddBelow_carrier L) l.2

lemma le_top' (l : L.Lvl) : (l : ℝ) ≤ L.top := le_csSup (bddAbove_carrier L) l.2

lemma top_mem (L : TechSpace) : L.top ∈ L.carrier := L.isCompact.sSup_mem L.nonempty

lemma exists_floor (L : TechSpace) (r : ℝ) :
    (∃ i : L.Lvl, (i : ℝ) ≤ r ∧ ∀ l : L.Lvl, (l : ℝ) ≤ r → l ≤ i) ∨ (∀ l : L.Lvl, r < l) := by
  by_cases h : (L.carrier ∩ Set.Iic r).Nonempty
  · left
    have hc : IsCompact (L.carrier ∩ Set.Iic r) := L.isCompact.inter_right isClosed_Iic
    have hm := hc.sSup_mem h
    refine ⟨⟨_, hm.1⟩, hm.2, fun l hl => ?_⟩
    exact le_csSup hc.bddAbove ⟨l.2, hl⟩
  · right
    intro l
    by_contra hl
    exact h ⟨l, l.2, le_of_not_gt hl⟩

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

lemma stop_real_le (ℓ : Ω → L.Lvl) (r : ℝ) :
    (∃ i : L.Lvl, (i : ℝ) ≤ r ∧ {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = {ω | ℓ ω ≤ i}) ∨
      {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = ∅ := by
  rcases exists_floor L r with ⟨i, hi, hmax⟩ | hnone
  · left
    refine ⟨i, hi, ?_⟩
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => hmax _ h, fun h => le_trans ((lvl_le_iff _ _).1 h) hi⟩
  · right
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hnone _

lemma isStopLevel_iff {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} :
    IsStopLevel F ℓ ↔ ∀ i : L.Lvl, MeasurableSet[F i] {ω | ℓ ω ≤ i} := by
  unfold IsStopLevel IsStoppingTime
  simp only [WithTop.coe_le_coe]

lemma measurableSet_stop_le {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (i : L.Lvl) : MeasurableSet[F i] {ω | ℓ ω ≤ i} := isStopLevel_iff.1 hℓ i

lemma measurableSet_stop_real_le {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (r : ℝ) (j : L.Lvl) (hrj : r ≤ j) : MeasurableSet[F j] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} := by
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]
    exact F.mono (show i ≤ j from (lvl_le_iff _ _).2 (le_trans hi hrj)) _ (measurableSet_stop_le hℓ i)
  · rw [heq]; exact @MeasurableSet.empty _ (F j)

lemma measurableSet_stop_real_le' {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (r : ℝ) : MeasurableSet[m0] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} := by
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]; exact F.le i _ (measurableSet_stop_le hℓ i)
  · rw [heq]; exact MeasurableSet.empty

lemma measurable_val_of_le {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl}
    (h : ∀ r : ℝ, MeasurableSet[m] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r}) :
    Measurable[m] (fun ω => ((ℓ ω : L.Lvl) : ℝ)) := by
  letI : MeasurableSpace Ω := m
  exact measurable_of_Iic h

lemma measurable_of_val {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl}
    (h : Measurable[m] (fun ω => ((ℓ ω : L.Lvl) : ℝ))) : Measurable[m] ℓ :=
  @Measurable.subtype_mk Ω ℝ m _ _ _ h (fun ω => (ℓ ω).2)

lemma measurable_stop {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable ℓ :=
  measurable_of_val (measurable_val_of_le (measurableSet_stop_real_le' hℓ))

lemma isStopLevel_const (F : Filtration L.Lvl m0) (i : L.Lvl) : IsStopLevel F (fun _ : Ω => i) :=
  isStoppingTime_const F i

lemma isStopLevel_max {F : Filtration L.Lvl m0} {ℓ₁ ℓ₂ : Ω → L.Lvl} (h₁ : IsStopLevel F ℓ₁)
    (h₂ : IsStopLevel F ℓ₂) : IsStopLevel F (fun ω => max (ℓ₁ ω) (ℓ₂ ω)) := by
  rw [isStopLevel_iff] at *
  intro i
  have : {ω | max (ℓ₁ ω) (ℓ₂ ω) ≤ i} = {ω | ℓ₁ ω ≤ i} ∩ {ω | ℓ₂ ω ≤ i} := by
    ext ω; simp
  rw [this]; exact (h₁ i).inter (h₂ i)

lemma isStopLevel_min {F : Filtration L.Lvl m0} {ℓ₁ ℓ₂ : Ω → L.Lvl} (h₁ : IsStopLevel F ℓ₁)
    (h₂ : IsStopLevel F ℓ₂) : IsStopLevel F (fun ω => min (ℓ₁ ω) (ℓ₂ ω)) := by
  rw [isStopLevel_iff] at *
  intro i
  have : {ω | min (ℓ₁ ω) (ℓ₂ ω) ≤ i} = {ω | ℓ₁ ω ≤ i} ∪ {ω | ℓ₂ ω ≤ i} := by
    ext ω; simp
  rw [this]; exact (h₁ i).union (h₂ i)

lemma stopSigma_le (F : Filtration L.Lvl m0) (ℓ : Ω → L.Lvl) : stopSigma F ℓ ≤ m0 := by
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  exact (iSup_le F.le) s hs.1

lemma measurableSet_stopSigma_iff_aux {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} {A : Set Ω}
    (hℓ : IsStopLevel F ℓ) (hA : MeasurableSet[stopSigma F ℓ] A) :
    MeasurableSet[⨆ t, F t] A ∧ ∀ i : L.Lvl, MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i}) := by
  unfold stopSigma at hA
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC t ht _ => exact ht
  | empty => exact ⟨@MeasurableSet.empty _ (⨆ t, F t), fun i => by
      simp only [Set.empty_inter]; exact @MeasurableSet.empty _ (F i)⟩
  | compl t _ ih =>
    refine ⟨ih.1.compl, fun i => ?_⟩
    have : tᶜ ∩ {ω | ℓ ω ≤ i} = {ω | ℓ ω ≤ i} \ (t ∩ {ω | ℓ ω ≤ i}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]
    exact (measurableSet_stop_le hℓ i).diff (ih.2 i)
  | iUnion s _ ih =>
    refine ⟨MeasurableSet.iUnion fun n => (ih n).1, fun i => ?_⟩
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun n => (ih n).2 i

lemma measurableSet_stopSigma_of {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} {A : Set Ω}
    (h1 : MeasurableSet[⨆ t, F t] A) (h2 : ∀ i : L.Lvl, MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i})) :
    MeasurableSet[stopSigma F ℓ] A :=
  MeasurableSpace.measurableSet_generateFrom ⟨h1, h2⟩

lemma measurableSet_stopSigma_inter {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {A : Set Ω} (hA : MeasurableSet[stopSigma F ℓ] A) (i : L.Lvl) :
    MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i}) := (measurableSet_stopSigma_iff_aux hℓ hA).2 i

lemma le_iSup_F (F : Filtration L.Lvl m0) (i : L.Lvl) {A : Set Ω} (hA : MeasurableSet[F i] A) :
    MeasurableSet[⨆ t, F t] A := le_iSup (fun t => F t) i A hA

lemma measurable_stopSigma_val {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[stopSigma F ℓ] (fun ω => ((ℓ ω : L.Lvl) : ℝ)) := by
  refine measurable_val_of_le fun r => measurableSet_stopSigma_of ?_ fun i => ?_
  · rcases stop_real_le ℓ r with ⟨j, _, heq⟩ | heq
    · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hℓ j)
    · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
  · have : {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} ∩ {ω | ℓ ω ≤ i} = {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ min r i} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff, lvl_le_iff]
    rw [this]
    exact measurableSet_stop_real_le hℓ _ i (min_le_right _ _)

lemma measurable_stopSigma {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[stopSigma F ℓ] ℓ := measurable_of_val (measurable_stopSigma_val hℓ)

lemma compactSpace (L : TechSpace) : CompactSpace L.Lvl := isCompact_iff_compactSpace.mp L.isCompact

lemma exists_bound (f : L.Lvl → ℝ) (hf : Continuous f) : ∃ C, ∀ l, |f l| ≤ C := by
  haveI := compactSpace L
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun l => by simpa [Real.norm_eq_abs] using hC l (Set.mem_univ l)⟩

def ContW (L : TechSpace) (w : StatePayoff) : Prop :=
  Continuous (fun l : L.Lvl => w.good l) ∧ Continuous (fun l : L.Lvl => w.bad l)

lemma contW_of_principal (L : TechSpace) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ContW L v := by
  constructor
  · have h := hv.good_C1.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp (h.mono L.nonneg)
  · have h := hv.bad_C1.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp (h.mono L.nonneg)

lemma contW_comp (L : TechSpace) {v : StatePayoff} (hv : ContW L v) {g : ℝ → ℝ}
    (hg : Continuous g) : ContW L (v.comp g) :=
  ⟨hg.comp hv.1, hg.comp hv.2⟩

lemma continuous_of_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) : Continuous g := by
  have := hg.continuousOn isOpen_univ
  exact continuousOn_univ.mp this

lemma contW_of_prefs (L : TechSpace) {v u : StatePayoff} (hv : IsPrincipalPayoff v)
    (hu : u ∈ AgentPrefs v) : ContW L u := by
  obtain ⟨g, _, hgc, rfl⟩ := hu
  exact contW_comp L (contW_of_principal L hv) (continuous_of_convex hgc)

noncomputable def rv (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : Ω → ℝ :=
  fun ω => w.ind (M.θ ω) (ℓ ω)

noncomputable def J (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : ℝ := ∫ ω, rv M w ℓ ω ∂M.P

lemma θ_abs_le (M : Model Ω) (ω : Ω) : |M.θ ω| ≤ 1 := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma θ_nonneg (M : Model Ω) (ω : Ω) : 0 ≤ M.θ ω := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma θ_le_one (M : Model Ω) (ω : Ω) : M.θ ω ≤ 1 := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma ind_eq (w : StatePayoff) (μ l : ℝ) : w.ind μ l = w.bad l + μ * (w.good l - w.bad l) := by
  unfold StatePayoff.ind; ring

lemma measurable_comp_lvl {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl} (hℓ : Measurable[m] ℓ)
    {f : L.Lvl → ℝ} (hf : Continuous f) : Measurable[m] (fun ω => f (ℓ ω)) :=
  hf.measurable.comp hℓ

lemma abs_ind_le (w : StatePayoff) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (l : ℝ) {Ca Cb : ℝ}
    (ha : |w.good l| ≤ Ca) (hb : |w.bad l| ≤ Cb) : |w.ind μ l| ≤ Ca + Cb := by
  unfold StatePayoff.ind
  have e1 : |μ * w.good l| ≤ |w.good l| := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  have e2 : |(1 - μ) * w.bad l| ≤ |w.bad l| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - μ)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  linarith [abs_add_le (μ * w.good l) ((1 - μ) * w.bad l)]

lemma measurable_rv (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : Measurable (rv M w ℓ) := by
  unfold rv StatePayoff.ind
  have ha := measurable_comp_lvl hℓ hw.1
  have hb := measurable_comp_lvl hℓ hw.2
  exact (M.θ_meas.mul ha).add ((measurable_const.sub M.θ_meas).mul hb)

lemma rv_bound (M : Model Ω) {w : StatePayoff} (hw : ContW L w) :
    ∃ C, ∀ (ℓ : Ω → L.Lvl) ω, |rv M w ℓ ω| ≤ C := by
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  exact ⟨Ca + Cb, fun ℓ ω => abs_ind_le w (θ_nonneg M ω) (θ_le_one M ω) _ (hCa _) (hCb _)⟩

lemma integrable_rv (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : Integrable (rv M w ℓ) M.P := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  exact Integrable.of_bound (measurable_rv M hw hℓ).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ℓ ω)

lemma payVal_eq (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    {w : StatePayoff} (hw : ContW L w) : payVal M F w ℓ = J M w ℓ := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := measurable_stopSigma hℓ
  have ham : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable[stopSigma F ℓ] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hdm : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) M.P :=
    integrable_condExp.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω ∂M.P =
      ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F ℓ) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← integral_condExp hm (f := fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h.symm)
  have e1 : payVal M F w ℓ = ∫ ω, (w.bad (ℓ ω) +
      (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) ∂M.P := by
    unfold payVal belief
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : J M w ℓ = ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold J rv
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb hdc, integral_add hb hdθ, key]

lemma eExp_congr_ae (P : Measure Ω) {X Y : Ω → EReal} (h : X =ᵐ[P] Y) : eExp P X = eExp P Y := by
  unfold eExp
  have h1 : ∫⁻ ω, (-X ω).toENNReal ∂P = ∫⁻ ω, (-Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  have h2 : ∫⁻ ω, (X ω).toENNReal ∂P = ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  rw [h1, h2]

lemma eExp_coe (P : Measure Ω) {f : Ω → ℝ} (hf : Integrable f P) :
    eExp P (fun ω => ((f ω : ℝ) : EReal)) = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  unfold eExp
  have hneg : ∀ ω, (-((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (-f ω) := fun ω => by
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  have hpos : ∀ ω, (((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (f ω) := fun ω =>
    EReal.real_coe_toENNReal _
  simp_rw [hneg, hpos]
  have h1 : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ⊤ := hf.neg.lintegral_lt_top.ne
  have h2 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤ := hf.lintegral_lt_top.ne
  rw [if_neg h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

lemma eExp_eq_bot (P : Measure Ω) {X : Ω → EReal} {B : Set Ω} (hB : MeasurableSet B)
    (hpos : P B ≠ 0) (hX : ∀ ω ∈ B, X ω = ⊥) : eExp P X = ⊥ := by
  unfold eExp
  have : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤ := by
    refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * P B := (ENNReal.top_mul hpos).symm
      _ = ∫⁻ ω, B.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂P := (lintegral_indicator_const hB _).symm
      _ ≤ ∫⁻ ω, (-X ω).toENNReal ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω, hX ω hω]; simp
        · rw [Set.indicator_of_notMem hω]; exact zero_le
  rw [if_pos this]

variable {M : Model Ω}

lemma integrable_ind_belief (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {w : StatePayoff} (hw : ContW L w) :
    Integrable (fun ω => w.ind (belief M F ℓ ω) (ℓ ω)) M.P := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := (measurable_stopSigma hℓ).mono hm le_rfl
  have ham : Measurable (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    hbm.aestronglyMeasurable Cb (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * belief M F ℓ ω) M.P :=
    integrable_condExp.bdd_mul (ham.sub hbm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _)))
  have : (fun ω => w.ind (belief M F ℓ ω) (ℓ ω)) =
      fun ω => w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * belief M F ℓ ω := by
    ext ω; rw [ind_eq]; ring
  rw [this]; exact hb.add hdc

lemma sandbox_apply (ℓbar : Ω → L.Lvl) (s : L.Lvl) (ω : Ω) :
    sandbox ℓbar s ω = if s ≤ ℓbar ω then 0 else ⊤ := rfl

open Classical in

lemma agentObj_sandbox {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : ContW L u)
    {ℓbar : Ω → L.Lvl} (hℓbar : Measurable ℓbar) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F.F ℓ) :
    agentObj S F u (sandbox ℓbar) ℓ =
      if ∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω then ((J M u ℓ : ℝ) : EReal) else ⊥ := by
  unfold agentObj
  split_ifs with h
  · rw [eExp_congr_ae M.P (Y := fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal))]
    · rw [eExp_coe M.P (integrable_ind_belief M hℓ hu), ← payVal, payVal_eq M hℓ hu]
    · filter_upwards [h] with ω hω
      rw [sandbox_apply, if_pos hω, sub_zero]
  · have hB : MeasurableSet {ω | ℓbar ω < ℓ ω} :=
      measurableSet_lt hℓbar (measurable_stop hℓ)
    refine eExp_eq_bot M.P hB ?_ fun ω hω => ?_
    · intro h0
      apply h
      have : ∀ᵐ ω ∂M.P, ω ∉ {ω | ℓbar ω < ℓ ω} := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with ω hω
      simpa [not_lt] using hω
    · rw [sandbox_apply, if_neg (not_le.mpr hω)]
      simp

lemma bddAbove_range_lvl (f : ℕ → L.Lvl) : BddAbove (Set.range fun n => (f n : ℝ)) := by
  obtain ⟨b, hb⟩ := bddAbove_carrier L
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (f n).2⟩

lemma bddBelow_range_lvl (f : ℕ → L.Lvl) : BddBelow (Set.range fun n => (f n : ℝ)) := by
  obtain ⟨b, hb⟩ := bddBelow_carrier L
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (f n).2⟩

lemma iSup_mem_L (f : ℕ → L.Lvl) : (⨆ n, (f n : ℝ)) ∈ L.carrier := by
  have hsub : Set.range (fun n => (f n : ℝ)) ⊆ L.carrier := by rintro _ ⟨n, rfl⟩; exact (f n).2
  exact L.isCompact.isClosed.closure_subset_iff.mpr hsub
    (csSup_mem_closure (Set.range_nonempty _) (bddAbove_range_lvl f))

lemma iInf_mem_L (f : ℕ → L.Lvl) : (⨅ n, (f n : ℝ)) ∈ L.carrier := by
  have hsub : Set.range (fun n => (f n : ℝ)) ⊆ L.carrier := by rintro _ ⟨n, rfl⟩; exact (f n).2
  exact L.isCompact.isClosed.closure_subset_iff.mpr hsub
    (csInf_mem_closure (Set.range_nonempty _) (bddBelow_range_lvl f))

noncomputable def lsup (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨆ n, ((ℓs n ω : L.Lvl) : ℝ), iSup_mem_L (fun n => ℓs n ω)⟩

noncomputable def linf (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨅ n, ((ℓs n ω : L.Lvl) : ℝ), iInf_mem_L (fun n => ℓs n ω)⟩

lemma lsup_val (ℓs : ℕ → Ω → L.Lvl) (ω : Ω) :
    ((lsup ℓs ω : L.Lvl) : ℝ) = ⨆ n, ((ℓs n ω : L.Lvl) : ℝ) := rfl

lemma linf_val (ℓs : ℕ → Ω → L.Lvl) (ω : Ω) :
    ((linf ℓs ω : L.Lvl) : ℝ) = ⨅ n, ((ℓs n ω : L.Lvl) : ℝ) := rfl

lemma le_lsup (ℓs : ℕ → Ω → L.Lvl) (n : ℕ) (ω : Ω) : ℓs n ω ≤ lsup ℓs ω := by
  rw [lvl_le_iff, lsup_val]
  exact le_ciSup (bddAbove_range_lvl (fun n => ℓs n ω)) n

lemma linf_le (ℓs : ℕ → Ω → L.Lvl) (n : ℕ) (ω : Ω) : linf ℓs ω ≤ ℓs n ω := by
  rw [lvl_le_iff, linf_val]
  exact ciInf_le (bddBelow_range_lvl (fun n => ℓs n ω)) n

lemma isStopLevel_lsup {F : Filtration L.Lvl m0} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, IsStopLevel F (ℓs n)) : IsStopLevel F (lsup ℓs) := by
  rw [isStopLevel_iff]
  intro i
  have : {ω | lsup ℓs ω ≤ i} = ⋂ n, {ω | ℓs n ω ≤ i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, lvl_le_iff, lsup_val]
    exact ciSup_le_iff (bddAbove_range_lvl (fun n => ℓs n ω))
  rw [this]
  exact MeasurableSet.iInter fun n => measurableSet_stop_le (h n) i

lemma isStopLevel_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, IsStopLevel F (ℓs n)) : IsStopLevel F (linf ℓs) := by
  rw [isStopLevel_iff]
  intro t
  refine hrc t _ ?_
  rw [MeasurableSpace.measurableSet_iInf]
  intro ε
  rw [MeasurableSpace.measurableSet_iInf]
  intro hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  have hset : {ω | linf ℓs ω ≤ t} =
      ⋂ k : ℕ, ⋃ n : ℕ, {ω | ((ℓs n ω : L.Lvl) : ℝ) ≤ (t : ℝ) + 1 / ((k + K : ℕ) + 1 : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, lvl_le_iff, linf_val]
    constructor
    · intro hω k
      have hpos : (0 : ℝ) < 1 / ((k + K : ℕ) + 1 : ℝ) := by positivity
      obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt hω (lt_add_of_pos_right _ hpos))
      exact ⟨n, hn.le⟩
    · intro hω
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨n, hn⟩ := hω k
      have h1 : (1 : ℝ) / ((k + K : ℕ) + 1 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
      have h2 := ciInf_le (bddBelow_range_lvl (fun n => ℓs n ω)) n
      linarith
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => ?_
  set r : ℝ := (t : ℝ) + 1 / ((k + K : ℕ) + 1 : ℝ) with hr
  have htr : (t : ℝ) ≤ r := by
    have : (0:ℝ) < 1 / ((k + K : ℕ) + 1 : ℝ) := by positivity
    linarith
  have hrε : r < (t : ℝ) + ε := by
    rw [hr]
    have : (1 : ℝ) / ((k + K : ℕ) + 1 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    linarith
  rcases exists_floor L r with ⟨i, hir, hmax⟩ | hnone
  · have heq : {ω | ((ℓs n ω : L.Lvl) : ℝ) ≤ r} = {ω | ℓs n ω ≤ i} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => hmax _ h, fun h => le_trans ((lvl_le_iff _ _).1 h) hir⟩
    rw [heq]
    have hti : t ≤ i := hmax t htr
    exact le_iSup₂ (f := fun l' (_ : t ≤ l' ∧ (l' : ℝ) < (t : ℝ) + ε) => F l') i
      ⟨hti, lt_of_le_of_lt hir hrε⟩ _ (measurableSet_stop_le (h n) i)
  · exact absurd (hnone t) (not_lt.mpr htr)

lemma J_tendsto (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓs : ℕ → Ω → L.Lvl}
    {ℓ : Ω → L.Lvl} (hmeas : ∀ n, Measurable (ℓs n))
    (hlim : ∀ ω, Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (ℓ ω : ℝ))) :
    Tendsto (fun n => J M w (ℓs n)) atTop (𝓝 (J M w ℓ)) := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  unfold J
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (measurable_rv M hw (hmeas n)).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _ ω) (ae_of_all _ fun ω => ?_)
  have h1 : Tendsto (fun n => ℓs n ω) atTop (𝓝 (ℓ ω)) := tendsto_subtype_rng.mpr (hlim ω)
  unfold rv StatePayoff.ind
  have ha := (hw.1.tendsto (ℓ ω)).comp h1
  have hb := (hw.2.tendsto (ℓ ω)).comp h1
  exact (tendsto_const_nhds.mul ha).add (tendsto_const_nhds.mul hb)

lemma tendsto_lsup_of_monotone {ℓs : ℕ → Ω → L.Lvl} (hmono : ∀ ω, Monotone fun n => ℓs n ω) (ω : Ω) :
    Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (lsup ℓs ω : ℝ)) := by
  rw [lsup_val]
  exact tendsto_atTop_ciSup (fun a b hab => (hmono ω hab)) (bddAbove_range_lvl _)

lemma tendsto_linf_of_antitone {ℓs : ℕ → Ω → L.Lvl} (hanti : ∀ ω, Antitone fun n => ℓs n ω) (ω : Ω) :
    Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (linf ℓs ω : ℝ)) := by
  rw [linf_val]
  exact tendsto_atTop_ciInf (fun a b hab => (hanti ω hab)) (bddBelow_range_lvl _)

def Feas (M : Model Ω) (F : Filtration L.Lvl m0) (τ ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F ℓ ∧ ∀ᵐ ω ∂M.P, ℓ ω ≤ τ ω

lemma feas_max {F : Filtration L.Lvl m0} {τ a b : Ω → L.Lvl} (ha : Feas M F τ a) (hb : Feas M F τ b) :
    Feas M F τ (fun ω => max (a ω) (b ω)) :=
  ⟨isStopLevel_max ha.1 hb.1, by filter_upwards [ha.2, hb.2] with ω h1 h2; exact max_le h1 h2⟩

lemma feas_min {F : Filtration L.Lvl m0} {τ a b : Ω → L.Lvl} (ha : Feas M F τ a) (hb : Feas M F τ b) :
    Feas M F τ (fun ω => min (a ω) (b ω)) :=
  ⟨isStopLevel_min ha.1 hb.1, by filter_upwards [ha.2] with ω h1; exact le_trans (min_le_left _ _) h1⟩

lemma feas_lsup {F : Filtration L.Lvl m0} {τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, Feas M F τ (ℓs n)) : Feas M F τ (lsup ℓs) := by
  refine ⟨isStopLevel_lsup fun n => (h n).1, ?_⟩
  have : ∀ᵐ ω ∂M.P, ∀ n, ℓs n ω ≤ τ ω := ae_all_iff.mpr fun n => (h n).2
  filter_upwards [this] with ω hω
  rw [lvl_le_iff, lsup_val]
  exact ciSup_le fun n => hω n

lemma feas_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {τ : Ω → L.Lvl}
    {ℓs : ℕ → Ω → L.Lvl} (h : ∀ n, Feas M F τ (ℓs n)) : Feas M F τ (linf ℓs) := by
  refine ⟨isStopLevel_linf hrc fun n => (h n).1, ?_⟩
  filter_upwards [(h 0).2] with ω hω
  exact le_trans (linf_le ℓs 0 ω) hω

lemma rv_max_min (M : Model Ω) (w : StatePayoff) (a b : Ω → L.Lvl) (ω : Ω) :
    rv M w (fun ω => max (a ω) (b ω)) ω + rv M w (fun ω => min (a ω) (b ω)) ω =
      rv M w a ω + rv M w b ω := by
  unfold rv
  rcases le_total (a ω) (b ω) with h | h
  · simp only [max_eq_right h, min_eq_left h]; ring
  · simp only [max_eq_left h, min_eq_right h]

lemma J_max_min (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {a b : Ω → L.Lvl}
    (ha : Measurable a) (hb : Measurable b) :
    J M w (fun ω => max (a ω) (b ω)) + J M w (fun ω => min (a ω) (b ω)) = J M w a + J M w b := by
  unfold J
  rw [← integral_add (integrable_rv M hw (ha.max hb)) (integrable_rv M hw (ha.min hb)),
    ← integral_add (integrable_rv M hw ha) (integrable_rv M hw hb)]
  congr 1; ext ω; exact rv_max_min M w a b ω

lemma J_le_bound (M : Model Ω) {w : StatePayoff} (hw : ContW L w) :
    ∃ C, ∀ ℓ : Ω → L.Lvl, Measurable ℓ → J M w ℓ ≤ C := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  refine ⟨C, fun ℓ hℓ => ?_⟩
  unfold J
  calc ∫ ω, rv M w ℓ ω ∂M.P ≤ ∫ _ω, C ∂M.P :=
        integral_mono (integrable_rv M hw hℓ) (integrable_const C) fun ω => (abs_le.mp (hC ℓ ω)).2
    _ = C := by simp

noncomputable def rmax (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) : ℕ → Ω → L.Lvl
  | 0 => ℓs m
  | n + 1 => fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω)

lemma rmax_succ (ℓs : ℕ → Ω → L.Lvl) (m n : ℕ) (ω : Ω) :
    rmax ℓs m (n + 1) ω = max (rmax ℓs m n ω) (ℓs (m + n + 1) ω) := rfl

lemma rmax_mono (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) : Monotone fun n => rmax ℓs m n ω :=
  monotone_nat_of_le_succ fun n => by rw [rmax_succ]; exact le_max_left _ _

lemma le_rmax (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) :
    ∀ n k, k ≤ n → ℓs (m + k) ω ≤ rmax ℓs m n ω := by
  intro n
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact le_rfl
  | succ n ih =>
    intro k hk
    rw [rmax_succ]
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact le_trans (ih k (Nat.lt_succ_iff.mp h)) (le_max_left _ _)
    · have : k = n + 1 := le_antisymm hk h
      subst this
      exact le_max_right _ _

lemma rmax_le (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) (x : L.Lvl) :
    ∀ n, (∀ k, k ≤ n → ℓs (m + k) ω ≤ x) → rmax ℓs m n ω ≤ x := by
  intro n
  induction n with
  | zero =>
    intro h
    have := h 0 le_rfl
    rw [Nat.add_zero] at this
    exact this
  | succ n ih =>
    intro h
    rw [rmax_succ]
    exact max_le (ih fun k hk => h k (Nat.le_succ_of_le hk)) (h (n + 1) le_rfl)

lemma rmax_feas {F : Filtration L.Lvl m0} {τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, Feas M F τ (ℓs n)) (m : ℕ) : ∀ n, Feas M F τ (rmax ℓs m n) := by
  intro n
  induction n with
  | zero => exact h m
  | succ n ih => exact feas_max ih (h _)

theorem exists_opt (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {τ : Ω → L.Lvl} {w : StatePayoff} (hw : ContW L w) :
    ∃ ℓ, Feas M F τ ℓ ∧ ∀ ℓ', Feas M F τ ℓ' → J M w ℓ' ≤ J M w ℓ := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := J_le_bound M hw
  set Vs : Set ℝ := {x | ∃ ℓ, Feas M F τ ℓ ∧ J M w ℓ = x} with hVs
  have hbot : Feas M F τ (fun _ => L.bot) :=
    ⟨isStopLevel_const F L.bot, ae_of_all _ fun ω => bot_le' _⟩
  have hne : Vs.Nonempty := ⟨_, _, hbot, rfl⟩
  have hbdd : BddAbove Vs := ⟨C, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hC ℓ (measurable_stop hℓ.1)⟩
  set V := sSup Vs with hV
  have hle : ∀ ℓ, Feas M F τ ℓ → J M w ℓ ≤ V := fun ℓ hℓ => le_csSup hbdd ⟨ℓ, hℓ, rfl⟩
  have happrox : ∀ n : ℕ, ∃ ℓ, Feas M F τ ℓ ∧ V - (1/2:ℝ)^n < J M w ℓ := by
    intro n
    have hp := pow_pos (by norm_num : (0:ℝ) < 1/2) n
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show V - (1/2:ℝ)^n < V by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ℓs hℓsF hℓsJ using happrox
  have hmeas : ∀ {ℓ}, Feas M F τ ℓ → Measurable ℓ := fun h => measurable_stop h.1
  have hmax : ∀ a b, Feas M F τ a → Feas M F τ b →
      J M w a + J M w b - V ≤ J M w (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    have h1 := J_max_min M hw (hmeas ha) (hmeas hb)
    have h2 := hle _ (feas_min ha hb)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M w (rmax ℓs m n) := by
    intro m n
    induction n with
    | zero =>
      have := hℓsJ m
      show _ ≤ J M w (ℓs m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmax _ _ (rmax_feas hℓsF m n) (hℓsF (m + n + 1))
      have h2 := hℓsJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M w (fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω))
      rw [e]; linarith
  set σ : ℕ → Ω → L.Lvl := fun m => lsup (rmax ℓs m) with hσ
  have hσF : ∀ m, Feas M F τ (σ m) := fun m => feas_lsup (rmax_feas hℓsF m)
  have hσJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M w (σ m) := by
    intro m
    have ht := J_tendsto M hw (fun n => hmeas (rmax_feas hℓsF m n))
      (tendsto_lsup_of_monotone (rmax_mono ℓs m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hσanti : ∀ ω, Antitone fun m => σ m ω := by
    intro ω
    refine antitone_nat_of_succ_le fun m => ?_
    show lsup (rmax ℓs (m+1)) ω ≤ lsup (rmax ℓs m) ω
    rw [lvl_le_iff, lsup_val]
    refine ciSup_le fun n => ?_
    refine (lvl_le_iff _ _).1 (rmax_le ℓs (m+1) ω (lsup (rmax ℓs m) ω) n fun k _ => ?_)
    have h1 := le_rmax ℓs m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans h1 (le_lsup _ (k+1) ω)
  refine ⟨linf σ, feas_linf hrc hσF, fun ℓ' hℓ' => le_trans (hle ℓ' hℓ') ?_⟩
  have ht := J_tendsto M hw (fun m => hmeas (hσF m)) (tendsto_linf_of_antitone hσanti)
  have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
    simpa using tendsto_const_nhds.sub this
  exact le_of_tendsto_of_tendsto' hlim ht hσJ

lemma integrable_val (M : Model Ω) {ℓ : Ω → L.Lvl} (hℓ : Measurable ℓ) :
    Integrable (fun ω => ((ℓ ω : L.Lvl) : ℝ)) M.P := by
  haveI := M.isProb
  refine Integrable.of_bound (measurable_subtype_coe.comp hℓ).aestronglyMeasurable
    (|L.top| + |((L.bot : L.Lvl) : ℝ)|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := bot_le' (ℓ ω)
  have h2 := le_top' (ℓ ω)
  rw [lvl_le_iff] at h1
  constructor
  · linarith [neg_abs_le ((L.bot : L.Lvl) : ℝ), abs_nonneg L.top]
  · linarith [le_abs_self L.top, abs_nonneg ((L.bot : L.Lvl) : ℝ)]

theorem exists_largest (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {τ : Ω → L.Lvl} {w : StatePayoff} (hw : ContW L w) :
    ∃ ρ, (Feas M F τ ρ ∧ ∀ ℓ', Feas M F τ ℓ' → J M w ℓ' ≤ J M w ρ) ∧
      ∀ ℓ', (Feas M F τ ℓ' ∧ ∀ ℓ'', Feas M F τ ℓ'' → J M w ℓ'' ≤ J M w ℓ') →
        ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
  haveI := M.isProb
  obtain ⟨ℓ0, hℓ0F, hℓ0⟩ := exists_opt M hrc (τ := τ) hw
  set V := J M w ℓ0 with hV
  have hmeas : ∀ {ℓ}, Feas M F τ ℓ → Measurable ℓ := fun h => measurable_stop h.1
  let Opt : (Ω → L.Lvl) → Prop := fun ℓ => Feas M F τ ℓ ∧ V ≤ J M w ℓ
  have hOptmax : ∀ a b, Opt a → Opt b → Opt (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    refine ⟨feas_max ha.1 hb.1, ?_⟩
    have h1 := J_max_min M hw (hmeas ha.1) (hmeas hb.1)
    have h2 := hℓ0 _ (feas_min ha.1 hb.1)
    linarith [ha.2, hb.2]
  let E : (Ω → L.Lvl) → ℝ := fun ℓ => ∫ ω, ((ℓ ω : L.Lvl) : ℝ) ∂M.P
  have hEle : ∀ ℓ : Ω → L.Lvl, Measurable ℓ → E ℓ ≤ L.top := by
    intro ℓ hℓ
    calc E ℓ ≤ ∫ _ω, L.top ∂M.P :=
          integral_mono (integrable_val M hℓ) (integrable_const _) fun ω => le_top' (ℓ ω)
      _ = L.top := by simp
  have hEmono : ∀ a b : Ω → L.Lvl, Measurable a → Measurable b → (∀ ω, a ω ≤ b ω) → E a ≤ E b :=
    fun a b ha hb hab => integral_mono (integrable_val M ha) (integrable_val M hb) fun ω => hab ω
  set Es : Set ℝ := {x | ∃ ℓ, Opt ℓ ∧ E ℓ = x} with hEs
  have hEne : Es.Nonempty := ⟨_, ℓ0, ⟨hℓ0F, le_rfl⟩, rfl⟩
  have hEbdd : BddAbove Es := ⟨L.top, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hEle ℓ (hmeas hℓ.1)⟩
  set s := sSup Es with hs
  have happ : ∀ n : ℕ, ∃ ℓ, Opt ℓ ∧ s - 1 / ((n : ℝ) + 1) < E ℓ := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hEne (show s - 1 / ((n:ℝ) + 1) < s by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ρs hρsO hρsE using happ
  have hRO : ∀ n, Opt (rmax ρs 0 n) := by
    intro n
    induction n with
    | zero => exact hρsO 0
    | succ n ih => exact hOptmax _ _ ih (hρsO _)
  have hρF : Feas M F τ (lsup (rmax ρs 0)) := feas_lsup fun n => (hRO n).1
  have hρJ : V ≤ J M w (lsup (rmax ρs 0)) :=
    ge_of_tendsto (J_tendsto M hw (fun n => hmeas (hRO n).1) (tendsto_lsup_of_monotone (rmax_mono ρs 0)))
      (Eventually.of_forall fun n => (hRO n).2)
  have hρE : s ≤ E (lsup (rmax ρs 0)) := by
    have hlim : Tendsto (fun n : ℕ => E (lsup (rmax ρs 0)) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (E (lsup (rmax ρs 0)))) := by
      have := (tendsto_const_nhds (x := E (lsup (rmax ρs 0)))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 : E (ρs n) ≤ E (rmax ρs 0 n) := hEmono _ _ (hmeas (hρsO n).1) (hmeas (hRO n).1)
      fun ω => by have := le_rmax ρs 0 ω n n le_rfl; rwa [Nat.zero_add] at this
    have h2 : E (rmax ρs 0 n) ≤ E (lsup (rmax ρs 0)) := hEmono _ _ (hmeas (hRO n).1)
      (hmeas hρF) fun ω => le_lsup _ n ω
    have h3 := hρsE n
    linarith
  refine ⟨lsup (rmax ρs 0), ⟨hρF, fun ℓ' hℓ' => le_trans (hℓ0 ℓ' hℓ') hρJ⟩, ?_⟩
  rintro ℓ' ⟨hF', hopt'⟩
  set ρ := lsup (rmax ρs 0) with hρ
  have hO' : Opt ℓ' := ⟨hF', hopt' ℓ0 hℓ0F⟩
  have hOm : Opt (fun ω => max (ℓ' ω) (ρ ω)) := hOptmax _ _ hO' ⟨hρF, hρJ⟩
  have hEm : E (fun ω => max (ℓ' ω) (ρ ω)) ≤ E ρ := le_trans (le_csSup hEbdd ⟨_, hOm, rfl⟩) hρE
  have hmm : Measurable (fun ω => max (ℓ' ω) (ρ ω)) := (hmeas hF').max (hmeas hρF)
  have hnn : 0 ≤ᵐ[M.P] fun ω => ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ) :=
    ae_of_all _ fun ω => sub_nonneg.mpr ((lvl_le_iff _ _).1 (le_max_right _ _))
  have hint := (integrable_val M hmm).sub (integrable_val M (hmeas hρF))
  have hzero : ∫ ω, (((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ)) ∂M.P = 0 := by
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))]
    have := integral_nonneg_of_ae hnn
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))] at this
    exact le_antisymm (by linarith) this
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  filter_upwards [hae] with ω hω
  have : ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) = ((ρ ω : L.Lvl) : ℝ) := by
    simpa [sub_eq_zero] using hω
  have h2 : max (ℓ' ω) (ρ ω) = ρ ω := Subtype.ext this
  rw [← h2]; exact le_max_left _ _

noncomputable def rd (g : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin g (Set.Ioi x) x

lemma rd_mono {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) : Monotone (rd g) := by
  intro x y hxy
  have := hgc.monotoneOn_rightDeriv (by simp : x ∈ interior Set.univ) (by simp) hxy
  exact this

lemma rd_le_slope {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    rd g x * (y - x) ≤ g y - g x := by
  have h := hgc.rightDeriv_le_slope_of_mem_interior (by simp : x ∈ interior Set.univ)
    (Set.mem_univ y) hxy
  rw [slope_def_field] at h
  unfold rd
  rwa [le_div_iff₀ (sub_pos.mpr hxy)] at h

lemma slope_le_rd {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    g y - g x ≤ rd g y * (y - x) := by
  have h := hgc.slope_le_leftDeriv_of_mem_interior (Set.mem_univ x)
    (by simp : y ∈ interior Set.univ) hxy
  have h2 := hgc.leftDeriv_le_rightDeriv_of_mem_interior (by simp : y ∈ interior Set.univ)
  rw [slope_def_field] at h
  unfold rd
  rw [div_le_iff₀ (sub_pos.mpr hxy)] at h
  nlinarith [sub_pos.mpr hxy]

lemma rd_nonneg {g : ℝ → ℝ} (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g) (x : ℝ) :
    0 ≤ rd g x := by
  have h := slope_le_rd hgc (show x - 1 < x by linarith)
  have : g (x - 1) < g x := hg (by linarith)
  nlinarith

lemma convex_gain {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x1 y1 x0 y0 : ℝ}
    (h1 : x1 ≤ y1) (h0 : y0 ≤ x0) (h01 : x0 ≤ x1) :
    rd g x1 * (y1 - x1) ≤ g y1 - g x1 ∧ rd g x1 * (y0 - x0) ≤ g y0 - g x0 := by
  constructor
  · rcases eq_or_lt_of_le h1 with h | h
    · rw [h]; simp
    · exact rd_le_slope hgc h
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [h]; simp
    · have e1 := slope_le_rd hgc h
      have e2 := rd_mono hgc h01
      have : 0 ≤ x0 - y0 := by linarith
      nlinarith

lemma v_facts {v : StatePayoff} (hv : IsPrincipalPayoff v) {m p : L.Lvl} (hmp : m ≤ p) :
    v.good m ≤ v.good p ∧ v.bad p ≤ v.bad m ∧ v.bad m ≤ v.good m := by
  have hm0 : (0 : ℝ) ≤ m := L.nonneg m.2
  have hp0 : (0 : ℝ) ≤ p := L.nonneg p.2
  refine ⟨hv.good_strictMono.monotoneOn hm0 hp0 hmp, hv.bad_strictAnti.antitoneOn hm0 hp0 hmp, ?_⟩
  have h1 : v.good 0 ≤ v.good m := hv.good_strictMono.monotoneOn (le_refl (0:ℝ)) hm0 hm0
  have h2 : v.bad m ≤ v.bad 0 := hv.bad_strictAnti.antitoneOn (le_refl (0:ℝ)) hm0 hm0
  rw [hv.good_zero] at h1; rw [hv.bad_zero] at h2
  linarith

lemma gain_pt {v : StatePayoff} (hv : IsPrincipalPayoff v) {g : ℝ → ℝ}
    (hgc : ConvexOn ℝ Set.univ g) {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) {m p : L.Lvl} (hmp : m ≤ p) :
    rd g (v.good m) * (v.ind θ p - v.ind θ m) ≤ (v.comp g).ind θ p - (v.comp g).ind θ m := by
  obtain ⟨h1, h0, h01⟩ := v_facts hv hmp
  obtain ⟨e1, e0⟩ := convex_gain hgc h1 h0 h01
  rcases hθ with rfl | rfl
  · simp only [StatePayoff.ind, StatePayoff.comp, Function.comp]; linarith
  · simp only [StatePayoff.ind, StatePayoff.comp, Function.comp]; linarith

lemma ereal_coe_le_bot {x : ℝ} : ¬ ((x : EReal) ≤ ⊥) := by
  intro h; exact EReal.coe_ne_bot x (le_bot_iff.mp h)

theorem sandbox_lower_bound {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {ℓs : Ω → L.Lvl}
    (hℓs : IsLStar S F u (sandbox ℓbar) ℓs) :
    J M M.v ℓbar ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  obtain ⟨g, _hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hsF := hℓs.1.1
  have hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hcon
    have h1 := hℓs.1.2 (fun _ => L.bot) (isStopLevel_const _ _)
    rw [agentObj_sandbox F huW hτm hsF, if_neg hcon, agentObj_sandbox F huW hτm
      (isStopLevel_const _ _), if_pos (ae_of_all _ fun ω => bot_le' _)] at h1
    exact ereal_coe_le_bot h1
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (ℓbar ω) with hm_def
  have hmF : IsStopLevel F.F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hfeas.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ ℓbar ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F.F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F.F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F.F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F.F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then ℓbar ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F.F ℓ' := by
    rw [isStopLevel_iff]; intro i
    have : {ω | ℓ' ω ≤ i} = ((A ∩ {ω | m ω ≤ i}) ∩ {ω | ℓbar ω ≤ i}) ∪ (Aᶜ ∩ {ω | m ω ≤ i}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hℓ'_def, Set.mem_ofPred_eq, if_pos hω, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false, true_and]
        exact ⟨fun h => ⟨le_trans (hmle ω) h, h⟩, fun h => h.2⟩
      · simp [hℓ'_def, hω]
    rw [this]
    exact ((measurableSet_stopSigma_inter hmF hA i).inter (measurableSet_stop_le hτF i)).union
      (measurableSet_stopSigma_inter hmF hAc i)
  have hℓ'le : ∀ ω, ℓ' ω ≤ ℓbar ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact le_rfl
    · simp only [hℓ'_def, if_neg hω]; exact hmle ω

  set c : Ω → ℝ := fun ω => rd g (M.v.good (m ω)) with hc_def
  have hcm : Measurable[stopSigma F.F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F.F m] h := hcm.indicator hA
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, hh_def]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hcb ω)
  have hΔint : Integrable Δ M.P :=
    (integrable_rv M hvW hτm).sub (integrable_rv M hvW (measurable_stop hmF))
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hpull : ∫ ω, h ω * Δ ω ∂M.P = ∫ ω, h ω * D ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F m) (μ := M.P)
      hhm.stronglyMeasurable hhΔint hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => h ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, hℓ'_def, if_pos hω, rv]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hmle ω)
    · have e : ℓ' ω = m ω := by simp [hℓ'_def, hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  have hpos : 0 ≤ ∫ ω, h ω * D ω ∂M.P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ A
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcnn ω) (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hJu : J M (M.v.comp g) m ≤ J M (M.v.comp g) ℓ' := by
    have hm' := integrable_rv M huW (measurable_stop hmF)
    have hl' := integrable_rv M huW (measurable_stop hℓ'F)
    have : J M (M.v.comp g) ℓ' - J M (M.v.comp g) m =
        ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P := by
      unfold J; rw [integral_sub hl' hm']
    have h2 : ∫ ω, h ω * Δ ω ∂M.P ≤ ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P :=
      integral_mono hhΔint (hl'.sub hm') hgain
    linarith
  have hopt' : IsOpt S F (M.v.comp g) (sandbox ℓbar) ℓ' := by
    refine ⟨hℓ'F, fun ℓ'' h'' => le_trans (hℓs.1.2 ℓ'' h'') ?_⟩
    rw [agentObj_sandbox F huW hτm hsF, if_pos hfeas, agentObj_sandbox F huW hτm hℓ'F,
      if_pos (ae_of_all _ hℓ'le)]
    exact EReal.coe_le_coe_iff.mpr (by rw [← hJm]; exact hJu)
  have hle' := hℓs.2 ℓ' hopt'
  have hΔA : ∀ᵐ ω ∂M.P, ω ∈ A → Δ ω = 0 := by
    filter_upwards [hle', hm_ae] with ω h1 h2 hω
    have e1 : ℓbar ω ≤ m ω := by
      simp only [hℓ'_def, if_pos hω] at h1
      rw [h2]; exact h1
    have e2 : m ω = ℓbar ω := le_antisymm (hmle ω) e1
    simp only [hΔ, rv, e2, sub_self]
  have key : ∫ ω, Δ ω ∂M.P ≤ 0 := by
    rw [← integral_condExp hle𝓜, ← integral_add_compl (hle𝓜 _ hA) integrable_condExp]
    have h1 : ∫ ω in A, D ω ∂M.P = 0 := by
      rw [hD, setIntegral_condExp hle𝓜 hΔint hA]
      exact setIntegral_eq_zero_of_ae_eq_zero hΔA
    have h2 : ∫ ω in Aᶜ, D ω ∂M.P ≤ 0 :=
      setIntegral_nonpos (hle𝓜 _ hAc) fun ω hω => not_lt.mp hω
    linarith
  have e : J M M.v ℓbar - J M M.v m = ∫ ω, Δ ω ∂M.P := by
    unfold J; rw [integral_sub (integrable_rv M hvW hτm) (integrable_rv M hvW (measurable_stop hmF))]
  rw [← hJm]; linarith

lemma measurableSet_lt_lvl {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (l : L.Lvl) : MeasurableSet[F l] {ω | ℓ ω < l} := by
  have : {ω | ℓ ω < l} = ⋃ n : ℕ, {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ (l : ℝ) - 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lvl_lt_iff]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_stop_real_le hℓ _ l (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)

lemma measurableSet_ge_lvl {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (l : L.Lvl) : MeasurableSet[F l] {ω | l ≤ ℓ ω} := by
  have : {ω | l ≤ ℓ ω} = {ω | ℓ ω < l}ᶜ := by ext ω; simp [not_lt]
  rw [this]; exact (measurableSet_lt_lvl hℓ l).compl

lemma sandbox_adapted {F : Filtration L.Lvl m0} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel F ℓbar)
    (l : L.Lvl) : Measurable[F l] (sandbox ℓbar l) := by
  classical
  unfold sandbox
  exact Measurable.ite (measurableSet_ge_lvl hℓbar l) measurable_const measurable_const

lemma sandbox_lsc (ℓbar : Ω → L.Lvl) (ω : Ω) : LowerSemicontinuous (fun l => sandbox ℓbar l ω) := by
  intro x y hy
  show ∀ᶠ x' in 𝓝 x, y < sandbox ℓbar x' ω
  change y < sandbox ℓbar x ω at hy
  by_cases hx : x ≤ ℓbar ω
  · rw [sandbox_apply, if_pos hx] at hy
    refine Eventually.of_forall fun x' => ?_
    by_cases h : x' ≤ ℓbar ω
    · simp only [sandbox_apply, if_pos h]; exact hy
    · simp only [sandbox_apply, if_neg h]; exact lt_of_lt_of_le hy le_top
  · rw [sandbox_apply, if_neg hx] at hy
    have : ∀ᶠ x' in 𝓝 x, ℓbar ω < x' := eventually_gt_nhds (not_le.mp hx)
    filter_upwards [this] with x' hx'
    simp only [sandbox_apply, if_neg (not_le.mpr hx')]; exact hy

lemma sandbox_toReal (ℓbar : Ω → L.Lvl) (s : L.Lvl) (ω : Ω) : (sandbox ℓbar s ω).toReal = 0 := by
  rw [sandbox_apply]; split_ifs <;> simp

lemma sandbox_progressive {F : Filtration L.Lvl m0} {ℓbar : Ω → L.Lvl}
    (hℓbar : IsStopLevel F ℓbar) : IsStronglyProgressive F (sandbox ℓbar) := by
  classical
  intro i

  have hpre : ∀ r : ℝ, MeasurableSet[F i]
      ((fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r) := by
    intro r
    by_cases hr : (i : ℝ) ≤ r
    · have : (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r = Set.univ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact le_trans (min_le_right _ _) hr
      rw [this]; exact @MeasurableSet.univ _ (F i)
    · have : (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r =
          {ω | ((ℓbar ω : L.Lvl) : ℝ) ≤ r} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, min_le_iff]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd h hr
        · exact Or.inl
      rw [this]
      exact measurableSet_stop_real_le hℓbar r i (le_of_lt (not_le.mp hr))
  have hmin : Measurable[F i] (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) := by
    letI : MeasurableSpace Ω := F i
    exact measurable_of_Iic hpre
  have hfst : Measurable[Subtype.instMeasurableSpace.prod (F i)]
      (fun p : Set.Iic i × Ω => ((p.1 : L.Lvl) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_subtype_coe).comp (@measurable_fst _ _ _ (F i))
  have hsnd : Measurable[Subtype.instMeasurableSpace.prod (F i)]
      (fun p : Set.Iic i × Ω => min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ)) :=
    hmin.comp (@measurable_snd _ _ Subtype.instMeasurableSpace (F i))
  have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (F i)]
      {p : Set.Iic i × Ω | ((p.1 : L.Lvl) : ℝ) ≤ min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ)} :=
    @measurableSet_le _ _ _ _ _ (Subtype.instMeasurableSpace.prod (F i)) _ _ _ _ _ hfst hsnd
  have heq : (fun p : Set.Iic i × Ω => sandbox ℓbar p.1 p.2) = fun p =>
      if ((p.1 : L.Lvl) : ℝ) ≤ min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ) then (0 : EReal) else ⊤ := by
    ext p
    rw [sandbox_apply]
    have hp : ((p.1 : L.Lvl) : ℝ) ≤ (i : ℝ) := p.1.2
    congr 1
    simp only [lvl_le_iff, le_min_iff, hp, and_true]
  rw [heq]
  exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable

lemma sandbox_wellPosed {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    WellPosed S (sandbox ℓbar) := by
  intro F u hu
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  obtain ⟨ρ, ⟨hρF, hρopt⟩, hρlarg⟩ := exists_largest M F.rc (τ := ℓbar) huW
  refine ⟨ρ, ⟨hρF.1, fun ℓ' h' => ?_⟩, fun ℓ' h' => ?_⟩
  · rw [agentObj_sandbox F huW hτm h', agentObj_sandbox F huW hτm hρF.1, if_pos hρF.2]
    split_ifs with hc
    · exact EReal.coe_le_coe_iff.mpr (hρopt ℓ' ⟨h', hc⟩)
    · exact bot_le
  · obtain ⟨hs, hopt⟩ := h'
    have h1 := hopt ρ hρF.1
    rw [agentObj_sandbox F huW hτm hρF.1, if_pos hρF.2, agentObj_sandbox F huW hτm hs] at h1
    split_ifs at h1 with hc
    · exact hρlarg ℓ' ⟨⟨hs, hc⟩, fun ℓ'' h'' =>
        le_trans (hρopt ℓ'' h'') (EReal.coe_le_coe_iff.mp h1)⟩
    · exact absurd h1 ereal_coe_le_bot

theorem sandbox_inPhi_v2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    InPhi_v2 S (sandbox ℓbar) := by
  refine ⟨⟨sandbox_adapted hℓbar, sandbox_lsc ℓbar, ?_⟩, sandbox_progressive hℓbar,
    sandbox_wellPosed hℓbar⟩
  have : (fun ℓ : {ℓ : Ω → L.Lvl // IsStopLevel S.G ℓ} => fun ω => (sandbox ℓbar (ℓ.1 ω) ω).toReal)
      = fun _ => fun _ => (0 : ℝ) := by
    funext ℓ ω; exact sandbox_toReal _ _ _
  rw [this]
  haveI := M.isProb
  exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const 0)

lemma outcome_spec {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    (h : ∃ ℓ, IsLStar S F u φ ℓ) :
    IsLStar S F u φ (lstar S F u φ) ∧ outcome S F u φ = payVal M F.F M.v (lstar S F u φ) := by
  have e : lstar S F u φ = h.choose := by unfold lstar; rw [dif_pos h]
  refine ⟨e ▸ h.choose_spec, ?_⟩
  unfold outcome; rw [if_pos h]

lemma J_eq_of_condExp_const (M : Model Ω) (F : Filtration L.Lvl m0) (i : L.Lvl) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable[F i] ℓ) {w : StatePayoff} (hw : ContW L w) {c : ℝ}
    (hc : M.P[M.θ | F i] =ᵐ[M.P] fun _ => c) : J M w ℓ = ∫ ω, w.ind c (ℓ ω) ∂M.P := by
  haveI := M.isProb
  have hm : F i ≤ m0 := F.le i
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have ham : Measurable[F i] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hℓ hw.1
  have hbm : Measurable[F i] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hℓ hw.2
  have hdm : Measurable[F i] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * c) M.P :=
    (integrable_const c).bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P =
      ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * c ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := F i) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← integral_condExp hm (f := fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω)]
    refine integral_congr_ae ?_
    filter_upwards [h1, hc] with ω h h'
    have h'' : M.P[fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω | F i] ω =
        (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | F i] ω := h
    rw [h'', h']
  have e1 : J M w ℓ = ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold J rv
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : ∫ ω, w.ind c (ℓ ω) ∂M.P =
      ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * c) ∂M.P := by
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb hdθ, integral_add hb hdc, key]

lemma J_const (M : Model Ω) (w : StatePayoff) (l : L.Lvl) :
    J M w (fun _ => l) = w.ind M.prior l := by
  haveI := M.isProb
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  unfold J rv StatePayoff.ind Model.prior
  have e : (fun ω => M.θ ω * w.good ((fun _ => l) ω : L.Lvl) + (1 - M.θ ω) * w.bad ((fun _ => l) ω : L.Lvl))
      = fun ω => M.θ ω * (w.good l - w.bad l) + w.bad l := by ext ω; ring
  rw [e, integral_add (hθ.mul_const _) (integrable_const _), integral_mul_const]
  simp; ring

end Aux

open Aux in
theorem theorem_1_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) :
    (∀ u ∈ AgentPrefs M.v, SolvesL_v2 S u (sandbox ℓbar)) ∧ SolvesD_v2 S (sandbox ℓbar) := by
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hin := sandbox_inPhi_v2 hτ
  have hvW := contW_of_principal L M.hv
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hup : ∀ φ', InPhi_v2 S φ' → ∀ u ∈ AgentPrefs M.v,
      outcome S G0 u φ' ≤ payVal M S.G M.v ℓbar := by
    intro φ' hφ' u hu
    obtain ⟨hL, he⟩ := outcome_spec (hφ'.2.2 G0 u hu)
    rw [he]
    exact hℓbar.1.2 _ hL.1.1
  have hlow : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      payVal M S.G M.v ℓbar ≤ outcome S F u (sandbox ℓbar) := by
    intro F u hu
    obtain ⟨hL, he⟩ := outcome_spec (hin.2.2 F u hu)
    rw [he, payVal_eq M hτ hvW, payVal_eq M hL.1.1 hvW]
    exact sandbox_lower_bound hτ F hu hL
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  refine ⟨fun u hu => ⟨hin, fun φ' hφ' => ?_⟩, ⟨hin, fun φ' hφ' => ?_⟩⟩
  · calc worstL S u φ' ≤ ((outcome S G0 u φ' : ℝ) : EReal) := iInf_le _ G0
      _ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (hup φ' hφ' u hu)
      _ ≤ worstL S u (sandbox ℓbar) :=
          le_iInf fun F => EReal.coe_le_coe_iff.mpr (hlow F u hu)
  · calc worstD S φ' ≤ ((outcome S G0 M.v φ' : ℝ) : EReal) :=
          (iInf_le _ G0).trans (iInf₂_le M.v hvprefs)
      _ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (hup φ' hφ' M.v hvprefs)
      _ ≤ worstD S (sandbox ℓbar) :=
          le_iInf fun F => le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr (hlow F u hu)

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

noncomputable def locPhi (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) : L.Lvl → Ω → EReal :=
  fun l ω => if h ω ≤ l then φ l ω else ⊤

noncomputable abbrev topLvJ (L : TechSpace) : L.Lvl := ⟨L.top, top_mem L⟩

lemma le_topLvJ (l : L.Lvl) : l ≤ topLvJ L := (lvl_le_iff _ _).2 (le_top' l)

lemma agentObj_loc {S : Setting M L} (F : Learning S) (u : StatePayoff) (φ : L.Lvl → Ω → EReal)
    {h ℓ : Ω → L.Lvl} (hle : ∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) :
    agentObj S F u (locPhi φ h) ℓ = agentObj S F u φ ℓ := by
  unfold agentObj
  apply eExp_congr_ae
  filter_upwards [hle] with ω hω
  simp only [locPhi, if_pos hω]

lemma agentObj_loc_bot {S : Setting M L} (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) {h ℓ : Ω → L.Lvl} (hhm : Measurable h) (hℓm : Measurable ℓ)
    (hle : ¬ ∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) :
    agentObj S F u (locPhi φ h) ℓ = ⊥ := by
  unfold agentObj
  refine eExp_eq_bot M.P (B := {ω | ℓ ω < h ω}) (measurableSet_lt hℓm hhm) ?_ ?_
  · rw [ae_iff] at hle; simpa only [not_le] using hle
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [locPhi, if_neg (not_le.mpr hω)]
    exact EReal.sub_top _

lemma isContOpt_loc_iff {S : Setting M L} (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (h ℓ : Ω → L.Lvl) :
    IsContOpt S F u (locPhi φ h) h ℓ ↔ IsContOpt S F u φ h ℓ := by
  unfold IsContOpt
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ℓ' h' hle => ?_⟩
    rw [← agentObj_loc F u φ hle, ← agentObj_loc F u φ h2]; exact h3 ℓ' h' hle
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ℓ' h' hle => ?_⟩
    rw [agentObj_loc F u φ hle, agentObj_loc F u φ h2]; exact h3 ℓ' h' hle

lemma isContLStar_loc_eq {S : Setting M L} (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) :
    IsContLStar S F u (locPhi φ h) h = IsContLStar S F u φ h := by
  funext ℓ; apply propext; unfold IsContLStar; simp only [isContOpt_loc_iff]

lemma contLStar_loc {S : Setting M L} (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) :
    contLStar S F u (locPhi φ h) h = contLStar S F u φ h := by
  unfold contLStar; rw [isContLStar_loc_eq]

lemma condDom_loc {S : Setting M L} (φ0 φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl)
    (E : Learning S → StatePayoff → Set Ω) :
    CondDom S φ0 (locPhi φ h) h E ↔ CondDom S φ0 φ h E := by
  unfold CondDom CondWeakDom; simp only [contLStar_loc]

lemma contWellPosed_loc {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) : ContWellPosed S (locPhi φ h) := by
  intro F u hu h2 hh2
  have hhm : Measurable h := measurable_stop hh
  have hk : IsStopLevel S.G (fun ω => max (h ω) (h2 ω)) := isStopLevel_max hh hh2
  obtain ⟨ℓ2, ⟨hℓ2s, hℓ2k, hℓ2opt⟩, hℓ2larg⟩ := hwp F u hu _ hk
  have hℓ2h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ2 ω := hℓ2k.mono fun ω hω => le_trans (le_max_left _ _) hω
  have hℓ2h2 : ∀ᵐ ω ∂M.P, h2 ω ≤ ℓ2 ω := hℓ2k.mono fun ω hω => le_trans (le_max_right _ _) hω
  have hopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h2 ω ≤ ℓ' ω) →
      agentObj S F u (locPhi φ h) ℓ' ≤ agentObj S F u (locPhi φ h) ℓ2 := by
    intro ℓ' h' hle2
    by_cases hle : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω
    · rw [agentObj_loc F u φ hle, agentObj_loc F u φ hℓ2h]
      exact hℓ2opt ℓ' h' (by filter_upwards [hle, hle2] with ω a b; exact max_le a b)
    · rw [agentObj_loc_bot F u φ hhm (measurable_stop h') hle]; exact bot_le
  by_cases hbot : agentObj S F u φ ℓ2 = ⊥
  · refine ⟨fun _ => topLvJ L, ⟨isStopLevel_const _ _, ae_of_all _ (fun ω => le_topLvJ _),
      fun ℓ' h' hle2 => ?_⟩, fun ℓ' _ => ae_of_all _ fun ω => le_topLvJ _⟩
    have := hopt ℓ' h' hle2
    rw [agentObj_loc F u φ hℓ2h, hbot] at this
    rw [le_bot_iff.mp this]; exact bot_le
  · refine ⟨ℓ2, ⟨hℓ2s, hℓ2h2, hopt⟩, fun ℓ' hℓ' => ?_⟩
    obtain ⟨h's, h'le2, h'opt⟩ := hℓ'
    have hle : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := by
      by_contra hc
      have h1 := h'opt ℓ2 hℓ2s hℓ2h2
      rw [agentObj_loc_bot F u φ hhm (measurable_stop h's) hc, agentObj_loc F u φ hℓ2h] at h1
      exact hbot (le_bot_iff.mp h1)
    refine hℓ2larg ℓ' ⟨h's, by filter_upwards [hle, h'le2] with ω a b; exact max_le a b,
      fun ℓ'' h'' hle'' => ?_⟩
    have hle''h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ'' ω :=
      hle''.mono fun ω hω => le_trans (le_max_left _ _) hω
    have hle''h2 : ∀ᵐ ω ∂M.P, h2 ω ≤ ℓ'' ω :=
      hle''.mono fun ω hω => le_trans (le_max_right _ _) hω
    have := h'opt ℓ'' h'' hle''h2
    rwa [agentObj_loc F u φ hle''h, agentObj_loc F u φ hle] at this

lemma wellPosed_of_cont {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ) :
    WellPosed S φ := by
  intro F u hu
  obtain ⟨ℓ, ⟨hs, -, hopt⟩, hlarg⟩ := hwp F u hu (fun _ => L.bot) (isStopLevel_const _ _)
  exact ⟨ℓ, ⟨hs, fun ℓ' h' => hopt ℓ' h' (ae_of_all _ fun ω => bot_le' _)⟩,
    fun ℓ' hℓ' => hlarg ℓ' ⟨hℓ'.1, ae_of_all _ fun ω => bot_le' _, fun ℓ'' h'' _ => hℓ'.2 ℓ'' h''⟩⟩

lemma ui_of_abs_le {ι : Type*} {P : Measure Ω} {f g : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) (hg : ∀ i, AEStronglyMeasurable (g i) P)
    (hle : ∀ i ω, |g i ω| ≤ |f i ω|) : UniformIntegrable g 1 P := by
  obtain ⟨-, hfu, C, hC⟩ := hf
  refine ⟨hg, fun ε hε => ?_, C, fun i => le_trans (eLpNorm_mono fun ω => ?_) (hC i)⟩
  · obtain ⟨δ, hδ, hδ'⟩ := hfu hε
    refine ⟨δ, hδ, fun i s hs hμ => le_trans (eLpNorm_mono fun ω => ?_) (hδ' i s hs hμ)⟩
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hle i ω
    · simp [Set.indicator_of_notMem hω]
  · simp only [Real.norm_eq_abs]; exact hle i ω

lemma meas_loc {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφm : ∀ l, Measurable[S.G l] (φ l))
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (l : L.Lvl) :
    Measurable[S.G l] (locPhi φ h l) := by
  exact Measurable.ite (m := S.G l) (measurableSet_stop_le hh l) (hφm l) measurable_const

lemma inPhi_loc {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) : InPhi S (locPhi φ h) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  refine ⟨meas_loc hφ.1 hh, fun ω => continuous_of_discreteTopology.lowerSemicontinuous, ?_⟩
  refine ui_of_abs_le hφ.2.2 (fun ℓ => ?_) (fun ℓ ω => ?_)
  · have he : (fun ω => (locPhi φ h (ℓ.1 ω) ω).toReal) =
        {ω | h ω ≤ ℓ.1 ω}.indicator (fun ω => (φ (ℓ.1 ω) ω).toReal) := by
      funext ω; by_cases hω : h ω ≤ ℓ.1 ω <;> simp [locPhi, Set.indicator, hω]
    rw [he]
    exact (hφ.2.2.1 ℓ).indicator (measurableSet_le (measurable_stop hh) (measurable_stop ℓ.2))
  · by_cases hω : h ω ≤ ℓ.1 ω
    · simp [locPhi, hω]
    · simp [locPhi, hω]

lemma prog_loc {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) :
    IsStronglyProgressive S.G (locPhi φ h) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  intro i
  have hm : Measurable[Subtype.instMeasurableSpace.prod (S.G i)]
      (fun p : Set.Iic i × Ω => locPhi φ h p.1 p.2) := by
    refine measurable_from_prod_countable_right (mβ := S.G i) (fun x => ?_)
    exact (meas_loc hφ.1 hh x.1).mono (S.G.mono x.2) le_rfl
  exact hm.stronglyMeasurable

lemma inPhi_v2_loc {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) :
    InPhi_v2 S (locPhi φ h) :=
  ⟨inPhi_loc hfin hφ.1 hh, prog_loc hfin hφ.1 hh, wellPosed_of_cont (contWellPosed_loc hwp hh)⟩

lemma noInf_loc {S : Setting M L} {φ : L.Lvl → Ω → EReal} {h : Ω → L.Lvl}
    (hun : ∀ t, IsStopLevel S.G t → M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} = 0) :
    NoInfSubsidy S (locPhi φ h) := by
  intro t ht
  have h0 : ∀ᵐ ω ∂M.P, ¬ (h ω ≤ t ω ∧ φ (t ω) ω = ⊥) := ae_iff.2 (by simpa only [not_not] using hun t ht)
  filter_upwards [h0] with ω hω
  by_cases hle : h ω ≤ t ω
  · simp only [locPhi, if_pos hle]; exact fun e => hω ⟨hle, e⟩
  · simp only [locPhi, if_neg hle]; exact top_ne_bot

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace PathAux

variable {L : TechSpace}

lemma topMem (L : TechSpace) : L.top ∈ L.carrier := L.isCompact.sSup_mem L.nonempty

lemma le_top' {l : ℝ} (hl : l ∈ L.carrier) : l ≤ L.top := le_csSup L.isCompact.bddAbove hl

lemma bot_le' (l : L.Lvl) : L.bot ≤ l :=
  show sInf L.carrier ≤ (l : ℝ) from csInf_le L.isCompact.bddBelow l.2

lemma exists_rightDense (L : TechSpace) :
    ∃ D : Set L.Lvl, D.Countable ∧
      ∀ l : L.Lvl, ∀ ε : ℝ, 0 < ε → ∃ d ∈ D, l ≤ d ∧ (d : ℝ) < l + ε := by
  rcases L.discrete_or_continuous with hfin | ⟨a, b, hab, hL⟩
  · haveI : Finite L.Lvl := hfin.to_subtype
    exact ⟨univ, countable_univ, fun l ε hε => ⟨l, mem_univ _, le_rfl, by linarith⟩⟩
  · have htop : L.top = b := by
      unfold TechSpace.top; rw [hL]; exact csSup_Icc hab
    set topL : L.Lvl := ⟨L.top, topMem L⟩
    refine ⟨(Subtype.val ⁻¹' range ((↑) : ℚ → ℝ)) ∪ {topL}, ?_, ?_⟩
    · exact ((countable_range _).preimage Subtype.val_injective).union (countable_singleton _)
    · intro l ε hε
      have hl : (l : ℝ) ∈ Icc a b := by rw [← hL]; exact l.2
      rcases (le_top' l.2).lt_or_eq with hlt | heq
      · rw [htop] at hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : (l : ℝ) < l + ε) hlt)
        have hqL : (q : ℝ) ∈ L.carrier := by
          rw [hL]; exact ⟨hl.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩
        refine ⟨⟨q, hqL⟩, Or.inl ⟨q, rfl⟩, hq1.le, ?_⟩
        exact hq2.trans_le (min_le_left _ _)
      · refine ⟨topL, Or.inr rfl, le_top' l.2, ?_⟩
        show L.top < l + ε
        rw [← heq]; linarith

lemma stop_le {Ω : Type*} [MeasurableSpace Ω] (G : Filtration L.Lvl ‹MeasurableSpace Ω›)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel G ℓ) (d : L.Lvl) :
    MeasurableSet[G d] {ω | ℓ ω ≤ d} := by
  have h := hℓ d
  have e : {ω | ℓ ω ≤ d} = {ω | ((ℓ ω : L.Lvl) : WithTop L.Lvl) ≤ (d : WithTop L.Lvl)} := by
    ext ω; simp only [mem_setOf_eq, WithTop.coe_le_coe]
  rw [e]; exact h

lemma shift_prog {Ω : Type*} [MeasurableSpace Ω] (G : Filtration L.Lvl ‹MeasurableSpace Ω›)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel G ℓ) (δ : ℝ) (hδ : 0 < δ) (t : L.Lvl) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (G t)]
      {p : Set.Iic t × Ω | (ℓ p.2 : ℝ) + δ ≤ ((p.1 : L.Lvl) : ℝ)} := by
  obtain ⟨D, hDc, hD⟩ := exists_rightDense L
  haveI : Countable D := hDc.to_subtype
  set ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ δ := fun n => by
    rw [hε]; exact div_le_self hδ.le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have hεlim : ∀ η : ℝ, 0 < η → ∃ n, ε n < η := fun η hη => by
    obtain ⟨n, hn⟩ := exists_nat_gt (δ / η)
    refine ⟨n, ?_⟩
    rw [hε, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hn
    nlinarith
  have heq : {p : Set.Iic t × Ω | (ℓ p.2 : ℝ) + δ ≤ ((p.1 : L.Lvl) : ℝ)} =
      ⋂ n : ℕ, ⋃ d : D, ⋃ (_ : (d : L.Lvl) ≤ t),
        ({x : Set.Iic t | ((d : L.Lvl) : ℝ) ≤ ((x : L.Lvl) : ℝ) - δ + ε n} ×ˢ
          {ω | ℓ ω ≤ (d : L.Lvl)}) := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_prod, exists_prop]
    constructor
    · intro hp n
      obtain ⟨d, hdD, hld, hdε⟩ := hD (ℓ p.2) (ε n) (hεpos n)
      have hpt : ((p.1 : L.Lvl) : ℝ) ≤ t := p.1.2
      refine ⟨⟨d, hdD⟩, ?_, ?_, hld⟩
      · show (d : ℝ) ≤ t
        have := hεle n; linarith
      · show (d : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) - δ + ε n
        linarith
    · intro h
      by_contra hcon
      push_neg at hcon
      obtain ⟨n, hn⟩ := hεlim _ (sub_pos.2 hcon)
      obtain ⟨d, -, h1, h2⟩ := h n
      have h2' : (ℓ p.2 : ℝ) ≤ ((d : L.Lvl) : ℝ) := h2
      linarith
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun d =>
    MeasurableSet.iUnion fun hdt => ?_
  refine @MeasurableSet.prod _ _ _ (G t) _ _ ?_ ?_
  · exact measurableSet_le measurable_const
      (((measurable_subtype_coe.comp measurable_subtype_coe).sub_const δ).add_const _)
  · exact G.mono hdt _ (stop_le G hℓ d)

lemma E_prog {Ω : Type*} [MeasurableSpace Ω] (G : Filtration L.Lvl ‹MeasurableSpace Ω›)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel G ℓ) {φ : L.Lvl → Ω → EReal}
    (hprog : IsStronglyProgressive G φ) (δ : ℝ) (hδ : 0 < δ) (c : EReal) :
    ProgMeasurableSet {p : L.Lvl × Ω | (ℓ p.2 : ℝ) + δ ≤ (p.1 : ℝ) ∧ φ p.1 p.2 ≤ c} G := by
  intro t
  have hφm : Measurable[Subtype.instMeasurableSpace.prod (G t)]
      (fun p : Set.Iic t × Ω => φ p.1 p.2) := (hprog t).measurable
  have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (G t)]
      ({p : Set.Iic t × Ω | (ℓ p.2 : ℝ) + δ ≤ ((p.1 : L.Lvl) : ℝ)} ∩
        ((fun p : Set.Iic t × Ω => φ p.1 p.2) ⁻¹' Iic c)) :=
    (shift_prog G hℓ δ hδ t).inter (hφm measurableSet_Iic)
  convert ((stronglyMeasurable_const (b := (1 : ℕ))).indicator hm) using 1
  ext p
  simp only [Function.curry, Set.indicator, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iic]

end PathAux

open PathAux in

theorem pathwise_of_stopLevels {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (hinf : ¬ L.carrier.Finite)
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (P : Measure Ω) [IsFiniteMeasure P]
    (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel G ℓbar)
    (φ : L.Lvl → Ω → EReal) (hprog : IsStronglyProgressive G φ)
    (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (hstop : ∀ s : Ω → L.Lvl, IsStopLevel G s → ∀ᵐ ω ∂P, ℓbar ω < s ω → φ (s ω) ω = ⊤) :
    ∀ᵐ ω ∂P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by
  classical
  obtain ⟨a, b, hab, hL⟩ := L.discrete_or_continuous.resolve_left hinf
  haveI : L.carrier.OrdConnected := by rw [hL]; exact ordConnected_Icc
  haveI : Inhabited L.carrier := ⟨L.bot⟩
  haveI : PolishSpace L.Lvl := L.isCompact.isClosed.polishSpace
  haveI : G.IsRightContinuous := isRightContinuous_mathlib G hG
  set topL : L.Lvl := ⟨L.top, topMem L⟩ with htopL
  have key : ∀ c k : ℕ, ∀ᵐ ω ∂P, ∀ l : L.Lvl,
      (ℓbar ω : ℝ) + 1 / ((k : ℝ) + 1) ≤ (l : ℝ) → ¬ φ l ω ≤ ((c : ℝ) : EReal) := by
    intro c k
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδ
    have hδpos : 0 < δ := by positivity
    set E : Set (L.Lvl × Ω) :=
      {p | (ℓbar p.2 : ℝ) + δ ≤ (p.1 : ℝ) ∧ φ p.1 p.2 ≤ ((c : ℝ) : EReal)} with hE
    have hEp : ProgMeasurableSet E G := E_prog G hℓbar hprog δ hδpos _

    set Sec : Ω → Set L.Lvl := fun ω => {j | L.bot ≤ j ∧ (j, ω) ∈ E} with hSec
    have hSecc : ∀ ω, IsClosed (Sec ω) := by
      intro ω
      show IsClosed ({j : L.Lvl | L.bot ≤ j} ∩ ({j : L.Lvl | (ℓbar ω : ℝ) + δ ≤ (j : ℝ)} ∩
        ((fun l => φ l ω) ⁻¹' Iic ((c : ℝ) : EReal))))
      refine (isClosed_le continuous_const continuous_id).inter ?_
      refine IsClosed.inter ?_ ?_
      · exact isClosed_le continuous_const continuous_subtype_val
      · exact (hlsc ω).isClosed_preimage _
    have hSecb : ∀ ω, BddBelow (Sec ω) := fun ω => ⟨L.bot, fun j hj => hj.1⟩

    set s : Ω → L.Lvl := fun ω => if (Sec ω).Nonempty then sInf (Sec ω) else topL with hs
    have hsmem : ∀ ω, (Sec ω).Nonempty → s ω ∈ Sec ω := fun ω hne => by
      simp only [hs, if_pos hne]
      exact (hSecc ω).csInf_mem hne (hSecb ω)
    have hdeb : ∀ (l : L.Lvl), l ≠ topL →
        {ω | s ω ≤ l} = {ω | debut E L.bot ω ≤ (l : WithTop L.Lvl)} := by
      intro l hl
      have hlt : (l : ℝ) < L.top := lt_of_le_of_ne (le_top' l.2)
        (fun h => hl (Subtype.ext h))
      ext ω
      simp only [mem_setOf_eq, debut, hittingAfter]
      by_cases hne : (Sec ω).Nonempty
      · have hex : ∃ j, L.bot ≤ j ∧ (j, ω) ∈ E := hne
        rw [if_pos hex]
        simp only [hs, if_pos hne, WithTop.coe_le_coe]
        rfl
      · have hex : ¬ ∃ j, L.bot ≤ j ∧ (j, ω) ∈ E := hne
        rw [if_neg hex]
        simp only [hs, if_neg hne, top_le_iff, WithTop.coe_ne_top, iff_false]
        intro h
        have : L.top ≤ (l : ℝ) := h
        linarith
    have hτ : ∀ l : L.Lvl, ∃ A : Set Ω, MeasurableSet[G l] A ∧ {ω | s ω ≤ l} =ᵐ[P] A := by
      intro l
      by_cases hl : l = topL
      · refine ⟨univ, MeasurableSet.univ, ?_⟩
        have : {ω | s ω ≤ l} = univ := eq_univ_of_forall fun ω => by
          show s ω ≤ l
          rw [hl]; exact le_top' (s ω).2
        rw [this]
        exact EventuallyEq.rfl
      · rw [hdeb l hl]
        exact debut_ae_measurableSet P G E hEp L.bot l
    obtain ⟨s', hs'stop, hs'eq⟩ := stopLevel_ae_modification G hG P s hτ
    filter_upwards [hs'eq, hstop s' hs'stop] with ω heq hω l hl hφl
    have hne : (Sec ω).Nonempty := ⟨l, bot_le' l, hl, hφl⟩
    obtain ⟨-, h1, h2⟩ := hsmem ω hne
    rw [heq] at hω
    have hlt : ℓbar ω < s ω := by
      show (ℓbar ω : ℝ) < (s ω : ℝ)
      linarith
    rw [hω hlt] at h2
    exact EReal.coe_ne_top _ (top_le_iff.1 h2)
  filter_upwards [ae_all_iff.2 fun c => ae_all_iff.2 fun k => key c k] with ω h l hl
  by_contra hne
  have hlt : (ℓbar ω : ℝ) < l := hl
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  obtain ⟨c, hc⟩ := exists_nat_ge (φ l ω).toReal
  apply h c k l (by linarith)
  by_cases hbot : φ l ω = ⊥
  · rw [hbot]; exact bot_le
  · rw [← EReal.coe_toReal hne hbot]
    exact EReal.coe_le_coe_iff.2 hc

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma lsc_loc {φ : L.Lvl → Ω → EReal} (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (h : Ω → L.Lvl) (ω : Ω) : LowerSemicontinuous (fun l => locPhi φ h l ω) := by
  intro l0 a ha
  by_cases hl0 : h ω ≤ l0
  · simp only [locPhi, if_pos hl0] at ha
    have h1 := hlsc ω l0 a ha
    filter_upwards [h1] with l hl
    simp only [locPhi]
    split_ifs
    · exact hl
    · exact lt_of_lt_of_le ha le_top
  · have hlt : l0 < h ω := lt_of_not_ge hl0
    simp only [locPhi, if_neg hl0] at ha
    filter_upwards [Iio_mem_nhds hlt] with l hl
    have hl' : l < h ω := hl
    simp only [locPhi, if_neg (not_le.2 hl')]
    exact ha

lemma ge_prog (G : Filtration L.Lvl m0) {h : Ω → L.Lvl} (hh : IsStopLevel G h) (t : L.Lvl) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (G t)]
      {p : Set.Iic t × Ω | h p.2 ≤ (p.1 : L.Lvl)} := by
  obtain ⟨D, hDc, hD⟩ := PathAux.exists_rightDense L
  haveI : Countable D := hDc.to_subtype
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεlim : ∀ η : ℝ, 0 < η → ∃ n, ε n < η := fun η hη => by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
    refine ⟨n, ?_⟩
    rw [hε, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hn
    nlinarith
  have heq : {p : Set.Iic t × Ω | h p.2 ≤ (p.1 : L.Lvl)} =
      ⋂ n : ℕ, ((⋃ d : D, ⋃ (_ : (d : L.Lvl) ≤ t),
        ({x : Set.Iic t | ((d : L.Lvl) : ℝ) ≤ ((x : L.Lvl) : ℝ) + ε n} ×ˢ
          {ω | h ω ≤ (d : L.Lvl)})) ∪
        ({x : Set.Iic t | ((t : L.Lvl) : ℝ) ≤ ((x : L.Lvl) : ℝ) + ε n} ×ˢ
          {ω | h ω ≤ t})) := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_union, mem_iUnion, mem_prod, exists_prop]
    constructor
    · intro hp n
      have hpt : ((p.1 : L.Lvl) : ℝ) ≤ t := p.1.2
      have hp' : (h p.2 : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) := hp
      by_cases hc : ((t : L.Lvl) : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) + ε n
      · exact Or.inr ⟨hc, hp.trans p.1.2⟩
      · push_neg at hc
        obtain ⟨d, hdD, hld, hdε⟩ := hD (h p.2) (ε n) (hεpos n)
        refine Or.inl ⟨⟨d, hdD⟩, ?_, ?_, hld⟩
        · show (d : ℝ) ≤ t
          linarith
        · show (d : ℝ) ≤ ((p.1 : L.Lvl) : ℝ) + ε n
          linarith
    · intro H
      by_contra hcon
      push_neg at hcon
      have hlt : ((p.1 : L.Lvl) : ℝ) < (h p.2 : ℝ) := hcon
      obtain ⟨n, hn⟩ := hεlim _ (sub_pos.2 hlt)
      rcases H n with ⟨d, -, h1, h2⟩ | ⟨h1, h2⟩
      · have h2' : (h p.2 : ℝ) ≤ ((d : L.Lvl) : ℝ) := h2
        linarith
      · have h2' : (h p.2 : ℝ) ≤ ((t : L.Lvl) : ℝ) := h2
        linarith
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.union
    (MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun hdt => ?_) ?_
  · refine @MeasurableSet.prod _ _ _ (G t) _ _ ?_ ?_
    · exact measurableSet_le measurable_const
        ((measurable_subtype_coe.comp measurable_subtype_coe).add_const _)
    · exact G.mono hdt _ (PathAux.stop_le G hh d)
  · refine @MeasurableSet.prod _ _ _ (G t) _ _ ?_ ?_
    · exact measurableSet_le measurable_const
        ((measurable_subtype_coe.comp measurable_subtype_coe).add_const _)
    · exact PathAux.stop_le G hh t

lemma prog_loc_gen {G : Filtration L.Lvl m0} {φ : L.Lvl → Ω → EReal}
    (hprog : IsStronglyProgressive G φ) {h : Ω → L.Lvl} (hh : IsStopLevel G h) :
    IsStronglyProgressive G (locPhi φ h) := by
  intro i
  have hφm : Measurable[Subtype.instMeasurableSpace.prod (G i)]
      (fun p : Set.Iic i × Ω => φ p.1 p.2) := (hprog i).measurable
  have hm : Measurable[Subtype.instMeasurableSpace.prod (G i)]
      (fun p : Set.Iic i × Ω => locPhi φ h p.1 p.2) :=
    Measurable.ite (m := Subtype.instMeasurableSpace.prod (G i)) (ge_prog G hh i) hφm
      (measurable_const (a := (⊤ : EReal)))
  exact hm.stronglyMeasurable

lemma inPhi_loc_gen {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) : InPhi S (locPhi φ h) := by
  refine ⟨meas_loc hφ.1 hh, fun ω => lsc_loc hφ.2.1 h ω, ?_⟩
  refine ui_of_abs_le hφ.2.2 (fun ℓ => ?_) (fun ℓ ω => ?_)
  · have he : (fun ω => (locPhi φ h (ℓ.1 ω) ω).toReal) =
        {ω | h ω ≤ ℓ.1 ω}.indicator (fun ω => (φ (ℓ.1 ω) ω).toReal) := by
      funext ω; by_cases hω : h ω ≤ ℓ.1 ω <;> simp [locPhi, Set.indicator, hω]
    rw [he]
    exact (hφ.2.2.1 ℓ).indicator (measurableSet_le (measurable_stop hh) (measurable_stop ℓ.2))
  · by_cases hω : h ω ≤ ℓ.1 ω
    · simp [locPhi, hω]
    · simp [locPhi, hω]

lemma inPhi_v2_loc_gen {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) :
    InPhi_v2 S (locPhi φ h) :=
  ⟨inPhi_loc_gen hφ.1 hh, prog_loc_gen hφ.2.1 hh, wellPosed_of_cont (contWellPosed_loc hwp hh)⟩

end Aux

end RobustTechReg

open RobustTechReg RobustTechReg.Aux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hinf : ¬ NoInfSubsidy S φ) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by
  by_cases hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0
  · exact theorem3_cont_case_reach_interval_v2 S ℓbar hℓbar huniq hLinf hp0 hp1 h hh φ hφ hwp hreach
  · have hun : ∀ t, IsStopLevel S.G t → M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} = 0 := by
      intro t ht; by_contra hc; exact hreach ⟨t, ht, hc⟩
    have hni : NoInfSubsidy S (locPhi φ h) := noInf_loc hun
    have hφ' : InPhi_v2 S (locPhi φ h) := inPhi_v2_loc_gen hφ hwp hh
    have hwp' : ContWellPosed S (locPhi φ h) := contWellPosed_loc hwp hh
    rw [← condDom_loc]
    by_cases hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0
    · exact theorem3_cont_case_top_interval_v2 S ℓbar hℓbar huniq hLinf hp0 hp1 h hh (locPhi φ h)
        hφ' hwp' hni hnt
    · exact theorem3_cont_case_interval_v2 S ℓbar hℓbar huniq hLinf hp0 hp1 h hh (locPhi φ h)
        hφ' hwp' hni hnt
