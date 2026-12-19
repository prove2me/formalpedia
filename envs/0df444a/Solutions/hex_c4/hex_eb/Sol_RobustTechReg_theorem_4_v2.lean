-- Prove2me | solution 1 for RobustTechReg.theorem_4_v2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:12:17.518306+00:00
-- url     : https://prove2.me/submissions/d36e6184-0362-4b40-b876-e208e6e8a575

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism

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

/-- The largest level below a real number `r` (if there is one). -/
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

/-- `{ℓ ≤ r}` for a real `r ≥ j`-free bound: it lies in `F i` for the floor level `i` of `r`. -/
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

/-- `{ℓ ≤ r}` is `F j`-measurable whenever `r ≤ j`. -/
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


/-! ### The stopped σ-algebra -/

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

/-! ### Bounded continuous payoffs on the technology space -/

lemma compactSpace (L : TechSpace) : CompactSpace L.Lvl := isCompact_iff_compactSpace.mp L.isCompact

lemma exists_bound (f : L.Lvl → ℝ) (hf : Continuous f) : ∃ C, ∀ l, |f l| ≤ C := by
  haveI := compactSpace L
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun l => by simpa [Real.norm_eq_abs] using hC l (Set.mem_univ l)⟩

/-- A payoff `w` is continuous on the technology space. -/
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

/-- The realized payoff `w(θ, ℓ)`. -/
noncomputable def rv (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : Ω → ℝ :=
  fun ω => w.ind (M.θ ω) (ℓ ω)

/-- `J(ℓ) = E[w(θ, ℓ)]`. -/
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

/-- **Tower property**: `E[W(µ_ℓ, ℓ)] = E[w(θ, ℓ)]` for every stopping level `ℓ`. -/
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


/-! ### Extended-real expectations -/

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
/-- The agent's objective under the sandbox: `E[u(θ, ℓ)]` if `ℓ ≤ ℓ̄` a.s., and `−∞` otherwise. -/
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


/-! ### Countable suprema and infima of stopping levels -/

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

/-- Pointwise supremum of countably many levels. -/
noncomputable def lsup (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨆ n, ((ℓs n ω : L.Lvl) : ℝ), iSup_mem_L (fun n => ℓs n ω)⟩

/-- Pointwise infimum of countably many levels. -/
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

/-! ### Continuity of `J` along converging stopping levels -/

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


/-! ### Existence of a (largest) optimal stopping level -/

/-- Feasible stopping levels: `F`-stopping levels below `τ` almost surely. -/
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

/-- Running maximum `max (ℓs m, …, ℓs (m+n))`. -/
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


/-! ### Convexity: continuation incentives under `v` transfer to `u = g ∘ v` -/

/-- The right derivative of `g`. -/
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

/-- The pointwise convexity bound behind Lemma 2: continuing from `m` to `p ≥ m` changes
`g ∘ v` by at least `g'₊(v(1,m))` times the change in `v`, in both states. -/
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

/-- **Lower bound for the sandbox** (the core of the proof of Theorem 1): whatever the agent's
learning process and preference, the agent's largest optimal stopping level under the sandbox
`φ*` gives the principal at least the payoff of the direct-experimentation level `ℓ̄`. -/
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
  -- the multiplier `c = g'₊(v(1, m))`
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


/-! ### The sandbox is an adaptive mechanism in `Φ` -/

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
  -- the real-valued `min (ℓ̄, i)` is `F i`-measurable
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

/-- `J(ℓ) = E[W(c, ℓ)]` when `ℓ` is `m`-measurable and the belief `E[θ | m]` is the constant `c`. -/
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

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg RobustTechReg.Aux

namespace T4Counter

/-! ### Technology space `{0, 1, 2}` -/

def L3 : TechSpace where
  carrier := {0, 1, 2}
  isCompact := (Set.toFinite _).isCompact
  nonempty := ⟨0, by simp⟩
  nonneg := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num
  discrete_or_continuous := Or.inl (Set.toFinite _)

instance : DiscreteTopology L3.Lvl := by
  show DiscreteTopology ↥({0, 1, 2} : Set ℝ)
  infer_instance

def a0 : L3.Lvl := ⟨0, by simp [L3]⟩
def a1 : L3.Lvl := ⟨1, by simp [L3]⟩
def a2 : L3.Lvl := ⟨2, by simp [L3]⟩

lemma lvl_cases (x : L3.Lvl) : x = a0 ∨ x = a1 ∨ x = a2 := by
  have hx := x.2
  simp only [L3, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

@[simp] lemma a0_val : (a0 : ℝ) = 0 := rfl
@[simp] lemma a1_val : (a1 : ℝ) = 1 := rfl
@[simp] lemma a2_val : (a2 : ℝ) = 2 := rfl

lemma le_a2 (x : L3.Lvl) : x ≤ a2 := by
  rw [lvl_le_iff]; rcases lvl_cases x with rfl | rfl | rfl <;> norm_num

lemma L3_top : L3.top = 2 := by
  have h1 : (2 : ℝ) ∈ L3.carrier := a2.2
  refine le_antisymm (csSup_le L3.nonempty fun y hy => ?_) (le_csSup (bddAbove_carrier L3) h1)
  have := le_a2 ⟨y, hy⟩
  exact this

lemma L3_bot : L3.bot = a0 := by
  apply Subtype.ext
  show sInf L3.carrier = 0
  refine le_antisymm (csInf_le (bddBelow_carrier L3) a0.2) (le_csInf L3.nonempty fun y hy => ?_)
  exact L3.nonneg hy

/-! ### Probability space -/

abbrev Ω := ℝ × ℝ

noncomputable def μU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProb_μU : IsProbabilityMeasure μU := by
  constructor
  rw [μU, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

noncomputable def P3 : Measure Ω := μU.prod μU

instance isProb_P3 : IsProbabilityMeasure P3 := by unfold P3; infer_instance

lemma μU_Iio {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : μU (Set.Iio a) = ENNReal.ofReal a := by
  rw [μU, Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio a ∩ Set.Icc 0 1 = Set.Ico 0 a := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith⟩
  rw [this, Real.volume_Ico, sub_zero]

lemma μU_Ici {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : μU (Set.Ici a) = ENNReal.ofReal (1 - a) := by
  rw [μU, Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici a ∩ Set.Icc 0 1 = Set.Icc a 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨h, _, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Icc]

/-- The three cells: `R1 = {θ = 1}`, `R2 = B` (bad news), `R3 = {θ = 0} \ B`. -/
def R1 : Set Ω := Set.Iio (1/4 : ℝ) ×ˢ Set.univ
def R2 : Set Ω := Set.Ici (1/4 : ℝ) ×ˢ Set.Iio (8/9 : ℝ)
def R3 : Set Ω := Set.Ici (1/4 : ℝ) ×ˢ Set.Ici (8/9 : ℝ)

lemma R1_meas : MeasurableSet R1 := measurableSet_Iio.prod MeasurableSet.univ
lemma R2_meas : MeasurableSet R2 := measurableSet_Ici.prod measurableSet_Iio
lemma R3_meas : MeasurableSet R3 := measurableSet_Ici.prod measurableSet_Ici

lemma P_R1 : P3.real R1 = 1/4 := by
  rw [measureReal_def, R1, P3, Measure.prod_prod, μU_Iio (by norm_num) (by norm_num), measure_univ,
    mul_one, ENNReal.toReal_ofReal (by norm_num)]

lemma P_R2 : P3.real R2 = 2/3 := by
  rw [measureReal_def, R2, P3, Measure.prod_prod, μU_Iio (by norm_num) (by norm_num),
    μU_Ici (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

lemma P_R3 : P3.real R3 = 1/12 := by
  rw [measureReal_def, R3, P3, Measure.prod_prod, μU_Ici (by norm_num) (by norm_num),
    μU_Ici (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

noncomputable def θ3 (ω : Ω) : ℝ := if ω.1 < 1/4 then 1 else 0

lemma θ3_meas : Measurable θ3 :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_const

lemma θ3_eq : θ3 = R1.indicator (fun _ => (1 : ℝ)) := by
  ext ω; simp [θ3, R1, Set.indicator, Set.mem_prod]

/-! ### Payoffs -/

noncomputable def v3 : StatePayoff where
  good := fun l => 3 * l / (1 + l)
  bad := fun l => -l ^ 2

lemma hv3 : IsPrincipalPayoff v3 where
  good_strictMono := by
    intro x hx y hy hxy
    simp only [v3]
    have hx' : (0:ℝ) ≤ x := hx
    have hy' : (0:ℝ) ≤ y := hy
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  bad_strictAnti := by
    intro x hx y hy hxy
    simp only [v3]
    have hx' : (0:ℝ) ≤ x := hx
    nlinarith
  good_C1 := by
    simp only [v3]
    refine ContDiffOn.div (contDiffOn_const.mul contDiffOn_id) (contDiffOn_const.add contDiffOn_id) ?_
    intro x hx; have : (0:ℝ) ≤ x := hx; linarith
  bad_C1 := by
    simp only [v3]
    exact (contDiffOn_id.pow 2).neg
  good_zero := by simp [v3]
  bad_zero := by simp [v3]

noncomputable def M3 : Model Ω where
  P := P3
  isProb := isProb_P3
  θ := θ3
  θ_meas := θ3_meas
  θ_binary := fun ω => by unfold θ3; split_ifs <;> simp
  v := v3
  hv := hv3

instance isProb_M3 : IsProbabilityMeasure M3.P := isProb_P3

lemma M3_prior : M3.prior = 1/4 := by
  show ∫ ω, θ3 ω ∂P3 = 1/4
  rw [θ3_eq, integral_indicator_const _ R1_meas, P_R1]; norm_num


/-! ### The regulator learns nothing -/

noncomputable def G3 : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω) where
  seq := fun _ => ⊥
  mono' := fun _ _ _ => le_rfl
  le' := fun _ => bot_le

lemma top'_G3 : Filtration.top' G3 = ⊥ := by
  unfold Filtration.top'; exact iSup_const

lemma G3_rc : IsRightContinuous G3 := fun _ => bot_le.trans' (by
  refine iInf_le_of_le 1 (iInf_le_of_le one_pos ?_)
  exact iSup₂_le fun _ _ => le_rfl)

lemma trim_bot_eq (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Filtration.top' G3 ≤ (inferInstance : MeasurableSpace Ω)) : μ.trim h = ν.trim h := by
  refine @Measure.ext _ (Filtration.top' G3) _ _ fun s hs => ?_
  rw [top'_G3, MeasurableSpace.measurableSet_bot_iff] at hs
  rw [trim_measurableSet_eq h (by rw [top'_G3]; exact (MeasurableSpace.measurableSet_bot_iff).2 hs),
    trim_measurableSet_eq h (by rw [top'_G3]; exact (MeasurableSpace.measurableSet_bot_iff).2 hs)]
  rcases hs with rfl | rfl <;> simp

lemma θ3_pre_one : θ3 ⁻¹' {1} = R1 := by
  ext ω; simp [θ3, R1, Set.mem_prod]

lemma θ3_pre_zero : θ3 ⁻¹' {0} = R1ᶜ := by
  ext ω; simp [θ3, R1, Set.mem_prod]

lemma P_R1_ne : P3 R1 ≠ 0 := by
  intro h; have := P_R1; rw [measureReal_def, h] at this; norm_num at this

lemma P_R1c_ne : P3 R1ᶜ ≠ 0 := by
  intro h
  have h1 : P3.real R1ᶜ = 0 := by rw [measureReal_def, h]; rfl
  rw [measureReal_compl R1_meas, P_R1] at h1
  norm_num at h1

lemma stateLaw_prob (t : ℝ) (ht : t = 0 ∨ t = 1) : IsProbabilityMeasure (M3.stateLaw t) := by
  unfold Model.stateLaw
  apply ProbabilityTheory.cond_isProbabilityMeasure
  rcases ht with rfl | rfl
  · show P3 (θ3 ⁻¹' {0}) ≠ 0; rw [θ3_pre_zero]; exact P_R1c_ne
  · show P3 (θ3 ⁻¹' {1}) ≠ 0; rw [θ3_pre_one]; exact P_R1_ne

lemma trims_eq : (M3.stateLaw 0).trim (Filtration.top'_le G3) =
    (M3.stateLaw 1).trim (Filtration.top'_le G3) := by
  haveI := stateLaw_prob 0 (Or.inl rfl)
  haveI := stateLaw_prob 1 (Or.inr rfl)
  exact trim_bot_eq _ _ _

lemma top_le_fst : MeasurableSpace.comap M3.θ inferInstance ≤ MeasurableSpace.comap Prod.fst inferInstance := by
  have : M3.θ = (fun y : ℝ => if y < 1/4 then (1:ℝ) else 0) ∘ Prod.fst := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le
    (Measurable.ite measurableSet_Iio measurable_const measurable_const))

noncomputable def S3 : Setting M3 L3 where
  G := G3
  G_rc := G3_rc
  signal := ⟨1, fun _ _ => fun _ => 0, fun _ => measurable_const,
    fun _ _ => continuousWithinAt_const, fun l => by
      simp only [MeasurableSpace.comap_const]
      exact (iSup₂_eq_bot.mpr fun _ _ => rfl).symm⟩
  absCont := fun _ _ => by rw [trims_eq]; exact ⟨fun _ h => h, fun _ h => h⟩
  adverse := fun _ _ h => absurd trims_eq.symm h
  rich := by
    refine ⟨Prod.snd, measurable_snd, ?_, ?_⟩
    · change P3.map Prod.snd = μU
      rw [P3, Measure.map_snd_prod, measure_univ, one_smul]
    · change Indep _ (MeasurableSpace.comap M3.θ inferInstance ⊔ Filtration.top' G3) M3.P
      rw [top'_G3, sup_bot_eq]
      have hind : IndepFun (fun ω : Ω => id ω.1) (fun ω : Ω => id ω.2) (μU.prod μU) :=
        indepFun_prod measurable_id measurable_id
      exact (indep_of_indep_of_le_right hind.symm top_le_fst)

lemma S3_noLearning : NoPrincipalLearning S3 := fun _ => rfl


/-! ### The agent's preference `u = g ∘ v` with `g(y) = max(y, 2y)` -/

noncomputable def g3 (y : ℝ) : ℝ := max y (2 * y)

lemma g3_strictMono : StrictMono g3 := fun x y h => by
  unfold g3
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  all_goals simp only [max_def]; split_ifs <;> linarith

lemma g3_convex : ConvexOn ℝ Set.univ g3 := by
  have h1 : ConvexOn ℝ Set.univ (fun y : ℝ => y) := convexOn_id convex_univ
  have h2 : ConvexOn ℝ Set.univ (fun y : ℝ => 2 * y) :=
    (convexOn_id convex_univ).smul (by norm_num : (0:ℝ) ≤ 2)
  exact h1.sup h2

noncomputable def f3 : StatePayoff := M3.v.comp g3

lemma f3_prefs : f3 ∈ AgentPrefs M3.v := ⟨g3, g3_strictMono, g3_convex, rfl⟩

lemma f3_ind0 (μ : ℝ) : f3.ind μ 0 = 0 := by
  simp [f3, StatePayoff.comp, StatePayoff.ind, M3, v3, g3]

lemma f3_ind1 (μ : ℝ) : f3.ind μ 1 = 4 * μ - 1 := by
  simp only [f3, StatePayoff.comp, StatePayoff.ind, M3, v3, g3, Function.comp]
  norm_num [max_def]; ring

lemma f3_ind2 (μ : ℝ) : f3.ind μ 2 = 8 * μ - 4 := by
  simp only [f3, StatePayoff.comp, StatePayoff.ind, M3, v3, g3, Function.comp]
  norm_num [max_def]; ring

lemma v3_ind0 (μ : ℝ) : M3.v.ind μ 0 = 0 := by simp [StatePayoff.ind, M3, v3]
lemma v3_ind1 (μ : ℝ) : M3.v.ind μ 1 = 5/2 * μ - 1 := by
  simp only [StatePayoff.ind, M3, v3]; norm_num; ring
lemma v3_ind2 (μ : ℝ) : M3.v.ind μ 2 = 6 * μ - 4 := by
  simp only [StatePayoff.ind, M3, v3]; norm_num; ring

lemma mem_L3 (l : ℝ) : l ∈ L3.carrier ↔ l = 0 ∨ l = 1 ∨ l = 2 := by
  show l ∈ ({0, 1, 2} : Set ℝ) ↔ _
  simp

lemma f3_ind_vals (μ l : ℝ) (hl : l ∈ L3.carrier) :
    f3.ind μ l = 0 ∨ (l = 1 ∧ f3.ind μ l = 4 * μ - 1) ∨ (l = 2 ∧ f3.ind μ l = 8 * μ - 4) := by
  rcases (mem_L3 l).1 hl with rfl | rfl | rfl
  · left; exact f3_ind0 μ
  · right; left; exact ⟨rfl, f3_ind1 μ⟩
  · right; right; exact ⟨rfl, f3_ind2 μ⟩

lemma argmax_bdd (μ : ℝ) :
    BddAbove {l | l ∈ L3.carrier ∧ ∀ l' ∈ L3.carrier, f3.ind μ l' ≤ f3.ind μ l} :=
  (bddAbove_carrier L3).mono fun _ h => h.1

lemma staticOpt_quarter : staticOpt f3 L3 (1/4) = 1 := by
  unfold staticOpt
  have : {l | l ∈ L3.carrier ∧ ∀ l' ∈ L3.carrier, f3.ind (1/4) l' ≤ f3.ind (1/4) l} = {0, 1} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, mem_L3]
    constructor
    · rintro ⟨h | h | h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rename_i hmax; have := hmax 0 (Or.inl rfl)
        rw [h, f3_ind0, f3_ind2] at this; norm_num at this
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, fun l' hl' => ?_⟩
        rcases hl' with rfl | rfl | rfl <;> simp only [f3_ind0, f3_ind1, f3_ind2] <;> norm_num
      · refine ⟨Or.inr (Or.inl rfl), fun l' hl' => ?_⟩
        rcases hl' with rfl | rfl | rfl <;> simp only [f3_ind0, f3_ind1, f3_ind2] <;> norm_num
  rw [this, csSup_pair]; norm_num

lemma staticOpt_lt (μ : ℝ) (h : μ < 1/4) : staticOpt f3 L3 μ = 0 := by
  unfold staticOpt
  have : {l | l ∈ L3.carrier ∧ ∀ l' ∈ L3.carrier, f3.ind μ l' ≤ f3.ind μ l} = {0} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_L3]
    constructor
    · rintro ⟨h' | h' | h', hmax⟩
      · exact h'
      · exfalso; have := hmax 0 (Or.inl rfl); rw [h', f3_ind0, f3_ind1] at this; linarith
      · exfalso; have := hmax 0 (Or.inl rfl); rw [h', f3_ind0, f3_ind2] at this; linarith
    · rintro rfl
      refine ⟨Or.inl rfl, fun l' hl' => ?_⟩
      rcases hl' with rfl | rfl | rfl <;> simp only [f3_ind0, f3_ind1, f3_ind2] <;> linarith
  rw [this, csSup_singleton]

lemma staticOpt_ge (μ : ℝ) (h : 1/4 ≤ μ) : 1 ≤ staticOpt f3 L3 μ := by
  unfold staticOpt
  by_cases h2 : μ ≤ 3/4
  · refine le_csSup (argmax_bdd μ) ⟨(mem_L3 1).2 (Or.inr (Or.inl rfl)), fun l' hl' => ?_⟩
    rcases (mem_L3 l').1 hl' with rfl | rfl | rfl <;> simp only [f3_ind0, f3_ind1, f3_ind2] <;>
      linarith
  · refine le_trans (by norm_num : (1:ℝ) ≤ 2)
      (le_csSup (argmax_bdd μ) ⟨(mem_L3 2).2 (Or.inr (Or.inr rfl)), fun l' hl' => ?_⟩)
    rcases (mem_L3 l').1 hl' with rfl | rfl | rfl <;> simp only [f3_ind0, f3_ind1, f3_ind2] <;>
      linarith

lemma bt1 : beliefThreshold f3 L3 1 = 1/4 := by
  unfold beliefThreshold
  rw [L3_top, if_neg (by norm_num)]
  have : {μ | μ ∈ Set.Icc (0:ℝ) 1 ∧ (1:ℝ) ≤ staticOpt f3 L3 μ} = Set.Icc (1/4) 1 := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨?_, h1⟩
      by_contra hlt
      rw [staticOpt_lt μ (not_le.mp hlt)] at h; norm_num at h
    · rintro ⟨h0, h1⟩
      exact ⟨⟨by linarith, h1⟩, staticOpt_ge μ h0⟩
  rw [this, csInf_Icc (by norm_num)]

lemma bt2 : beliefThreshold f3 L3 2 = 1 := by
  unfold beliefThreshold; rw [L3_top, if_pos rfl]

lemma wo_a0 : woPath f3 L3 M3.prior a0 = 1/4 := by
  unfold woPath; rw [M3_prior, staticOpt_quarter, if_pos (by simp)]
lemma wo_a1 : woPath f3 L3 M3.prior a1 = 1/4 := by
  unfold woPath; rw [M3_prior, staticOpt_quarter, if_neg (by simp)]; exact bt1
lemma wo_a2 : woPath f3 L3 M3.prior a2 = 1 := by
  unfold woPath; rw [M3_prior, staticOpt_quarter, if_neg (by norm_num)]; exact bt2

lemma wo_mono : Monotone (woPath f3 L3 M3.prior) := by
  intro x y hxy
  rw [lvl_le_iff] at hxy
  rcases lvl_cases x with rfl | rfl | rfl <;> rcases lvl_cases y with rfl | rfl | rfl <;>
    simp only [wo_a0, wo_a1, wo_a2, a0_val, a1_val, a2_val] at hxy ⊢
  all_goals first | (exfalso; linarith) | norm_num

lemma wo_bot : M3.prior ≤ woPath f3 L3 M3.prior L3.bot := by
  rw [L3_bot, wo_a0, M3_prior]

lemma wo_rc (l : L3.Lvl) : ContinuousWithinAt (woPath f3 L3 M3.prior) (Set.Ici l) l :=
  continuous_of_discreteTopology.continuousWithinAt


/-! ### The mechanism: zero tax everywhere (the sandbox at the top level) -/

noncomputable def φ3 : L3.Lvl → Ω → EReal := sandbox (fun _ => a2)

lemma φ3_zero (l : L3.Lvl) (ω : Ω) : φ3 l ω = 0 := by
  unfold φ3; rw [sandbox_apply, if_pos (le_a2 l)]

lemma φ3_inPhi : InPhi_v2 S3 φ3 := sandbox_inPhi_v2 (isStopLevel_const _ a2)

lemma hid : ∀ (l : L3.Lvl) (ω : Ω), ((f3.good l : ℝ) : EReal) - φ3 l ω = ((g3 (M3.v.good l) : ℝ) : EReal) ∧
    ((f3.bad l : ℝ) : EReal) - φ3 l ω = ((g3 (M3.v.bad l) : ℝ) : EReal) := fun l ω => by
  rw [φ3_zero, sub_zero, sub_zero]; exact ⟨rfl, rfl⟩

lemma f3W : ContW L3 f3 := contW_of_prefs L3 M3.hv f3_prefs
lemma v3W : ContW L3 M3.v := contW_of_principal L3 M3.hv

lemma agentObj_φ3 (F : Learning S3) {ℓ : Ω → L3.Lvl} (hℓ : IsStopLevel F.F ℓ) :
    agentObj S3 F f3 φ3 ℓ = ((J M3 f3 ℓ : ℝ) : EReal) := by
  unfold φ3
  rw [agentObj_sandbox F f3W measurable_const hℓ, if_pos (ae_of_all _ fun ω => le_a2 _)]

lemma outcome_eq (F : Learning S3) {ℓ : Ω → L3.Lvl} (hℓ : IsLStar S3 F f3 φ3 ℓ) :
    outcome S3 F f3 φ3 = J M3 M3.v ℓ := by
  obtain ⟨hL, he⟩ := outcome_spec (M := M3) ⟨ℓ, hℓ⟩
  rw [he, payVal_eq M3 hL.1.1 v3W]
  have h1 := hL.2 ℓ hℓ.1
  have h2 := hℓ.2 _ hL.1
  have : lstar S3 F f3 φ3 =ᵐ[M3.P] ℓ := by
    filter_upwards [h1, h2] with ω a b using le_antisymm b a
  exact integral_congr_ae (this.mono fun ω h => by simp only [rv, h])

/-! ### Under any weak-optimism process the agent stops at level 1 -/

lemma wo_belief (F : Learning S3) (hF : InducesWeakOptimism S3 F f3) :
    M3.P[M3.θ | F.F a1] =ᵐ[M3.P] fun _ => (1/4 : ℝ) := by
  have h := hF.2.2.2 a1
  rw [wo_a1] at h
  set E := M3.P[M3.θ | F.F a1] with hE
  have hint : ∫ ω, E ω ∂M3.P = 1/4 := by
    rw [hE, integral_condExp (F.F.le a1)]; exact M3_prior
  have hle : ∀ᵐ ω ∂M3.P, 0 ≤ 1/4 - E ω := h.mono fun ω h => by rcases h with h | h <;> rw [h] <;> norm_num
  have hI : Integrable (fun ω => 1/4 - E ω) M3.P := (integrable_const _).sub integrable_condExp
  have hz : ∫ ω, (1/4 - E ω) ∂M3.P = 0 := by
    rw [integral_sub (integrable_const _) integrable_condExp, hint]; simp
  have := (integral_eq_zero_iff_of_nonneg_ae hle hI).mp hz
  filter_upwards [this] with ω hω
  have : 1/4 - E ω = 0 := hω
  linarith

lemma measurable_F_a1 {m0 : MeasurableSpace Ω} (F : Filtration L3.Lvl m0) {ℓ : Ω → L3.Lvl}
    (hℓ : IsStopLevel F ℓ) : Measurable[F a1] ℓ := by
  refine measurable_of_val (measurable_val_of_le fun r => ?_)
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]
    rcases lvl_cases i with rfl | rfl | rfl
    · exact F.mono (show a0 ≤ a1 by rw [lvl_le_iff]; norm_num) _ (measurableSet_stop_le hℓ a0)
    · exact measurableSet_stop_le hℓ a1
    · have : {ω | ℓ ω ≤ a2} = Set.univ := by ext ω; simp [le_a2]
      rw [this]; exact @MeasurableSet.univ _ (F a1)
  · rw [heq]; exact @MeasurableSet.empty _ (F a1)

lemma J_f3_wo (F : Learning S3) (hF : InducesWeakOptimism S3 F f3) {ℓ : Ω → L3.Lvl}
    (hℓ : IsStopLevel F.F ℓ) : J M3 f3 ℓ = ∫ ω, f3.ind (1/4) (ℓ ω) ∂M3.P :=
  J_eq_of_condExp_const M3 F.F a1 (measurable_F_a1 F.F hℓ) f3W (wo_belief F hF)

lemma a0_ne_a2 : a0 ≠ a2 := fun h => by have := congrArg Subtype.val h; norm_num [a0, a2] at this
lemma a1_ne_a2 : a1 ≠ a2 := fun h => by have := congrArg Subtype.val h; norm_num [a1, a2] at this

lemma f3_quarter (l : L3.Lvl) : f3.ind (1/4) l = if l = a2 then -2 else 0 := by
  rcases lvl_cases l with rfl | rfl | rfl
  · rw [if_neg a0_ne_a2, a0_val, f3_ind0]
  · rw [if_neg a1_ne_a2, a1_val, f3_ind1]; norm_num
  · rw [if_pos rfl, a2_val, f3_ind2]; norm_num

lemma outcome_wo (F : Learning S3) (hF : InducesWeakOptimism S3 F f3) :
    outcome S3 F f3 φ3 = -3/8 := by
  obtain ⟨ℓs, hℓs⟩ := φ3_inPhi.2.2 F f3 f3_prefs
  rw [outcome_eq F hℓs]
  have hsF := hℓs.1.1
  have h1F : IsStopLevel F.F (fun _ => a1) := isStopLevel_const _ _
  have hJ1 : J M3 f3 (fun _ => a1) = 0 := by rw [J_const, M3_prior, a1_val, f3_ind1]; norm_num
  have hle0 : ∀ ℓ, IsStopLevel F.F ℓ → J M3 f3 ℓ ≤ 0 := fun ℓ hℓ => by
    rw [J_f3_wo F hF hℓ]
    refine integral_nonpos fun ω => ?_
    rw [f3_quarter]; split_ifs <;> norm_num
  -- `ℓs ≥ 1` since the constant level `1` is optimal
  have hopt1 : IsOpt S3 F f3 φ3 (fun _ => a1) := ⟨h1F, fun ℓ' h' => by
    rw [agentObj_φ3 F h', agentObj_φ3 F h1F, hJ1]
    exact EReal.coe_le_coe_iff.mpr (hle0 ℓ' h')⟩
  have hge := hℓs.2 _ hopt1
  -- `ℓs ≤ 1` since `J(ℓs) = 0`
  have hJs : 0 ≤ J M3 f3 ℓs := by
    have := hℓs.1.2 _ h1F
    rw [agentObj_φ3 F h1F, agentObj_φ3 F hsF, hJ1] at this
    exact EReal.coe_le_coe_iff.mp this
  have hzero : ∫ ω, f3.ind (1/4) (ℓs ω) ∂M3.P = 0 :=
    le_antisymm (by rw [← J_f3_wo F hF hsF]; exact hle0 _ hsF) (by rw [← J_f3_wo F hF hsF]; exact hJs)
  have hnp : ∀ᵐ ω ∂M3.P, 0 ≤ -f3.ind (1/4) (ℓs ω) := ae_of_all _ fun ω => by
    rw [f3_quarter]; split_ifs <;> norm_num
  have hint : Integrable (fun ω => -f3.ind (1/4) (ℓs ω)) M3.P := by
    have hm : Measurable (fun ω => -f3.ind (1/4) (ℓs ω)) :=
      measurable_comp_lvl (f := fun l : L3.Lvl => -f3.ind (1/4) l) (measurable_stop hsF)
        continuous_of_discreteTopology
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, f3_quarter]; split_ifs <;> norm_num
  have hz2 := (integral_eq_zero_iff_of_nonneg_ae hnp hint).mp (by rw [integral_neg, hzero, neg_zero])
  have hae : ∀ᵐ ω ∂M3.P, ℓs ω = a1 := by
    filter_upwards [hz2, hge] with ω h h'
    have h0 : f3.ind (1/4) (ℓs ω) = 0 := by have : -f3.ind (1/4) (ℓs ω) = 0 := h; linarith
    rw [f3_quarter] at h0
    rcases lvl_cases (ℓs ω) with e | e | e
    · exfalso; rw [e] at h'; revert h'; rw [lvl_le_iff]; norm_num
    · exact e
    · exfalso; rw [if_pos e] at h0; norm_num at h0
  have : J M3 M3.v ℓs = J M3 M3.v (fun _ => a1) :=
    integral_congr_ae (hae.mono fun ω h => by simp only [rv, h])
  rw [this, J_const, M3_prior, a1_val, v3_ind1]; norm_num


open Classical

lemma a0_ne_a1 : a0 ≠ a1 := fun h => by have := congrArg Subtype.val h; norm_num [a0, a1] at this

/-! ### A worse bad-news process: bad news at level 1 lifts the belief to `3/4` -/

noncomputable def σB : MeasurableSpace Ω := MeasurableSpace.generateFrom {R2}

lemma σB_le : σB ≤ (inferInstance : MeasurableSpace Ω) :=
  MeasurableSpace.generateFrom_le fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact R2_meas

noncomputable def F'seq (l : L3.Lvl) : MeasurableSpace Ω := if (l : ℝ) < 1 then ⊥ else σB

lemma F'seq_le_σB (l : L3.Lvl) : F'seq l ≤ σB := by
  unfold F'seq; split_ifs
  · exact bot_le
  · exact le_rfl

noncomputable def F'filt : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω) where
  seq := F'seq
  mono' := fun i j hij => by
    unfold F'seq
    split_ifs with h1 h2
    · exact le_rfl
    · exact bot_le
    · exfalso; exact h1 (lt_of_le_of_lt ((lvl_le_iff _ _).1 hij) ‹_›)
    · exact le_rfl
  le' := fun l => (F'seq_le_σB l).trans σB_le

lemma near_eq (l l' : L3.Lvl) (h1 : l ≤ l') (h2 : (l' : ℝ) < l + 1 / 2) : l' = l := by
  rw [lvl_le_iff] at h1
  rcases lvl_cases l with rfl | rfl | rfl <;> rcases lvl_cases l' with rfl | rfl | rfl <;>
    first | rfl | (norm_num at h1; done) | (norm_num at h2; done)

lemma F'_rc : IsRightContinuous F'filt := by
  intro l
  refine iInf_le_of_le (1 / 2) (iInf_le_of_le (by norm_num) ?_)
  refine iSup₂_le fun l' hl' => ?_
  rw [near_eq l l' hl'.1 hl'.2]

noncomputable def F' : Learning S3 := ⟨F'filt, F'_rc, fun _ => bot_le⟩

noncomputable def ωB : Ω := (1/2, 0)
noncomputable def ωc : Ω := (0, 0)
lemma ωB_mem : ωB ∈ R2 := by simp [ωB, R2, Set.mem_prod]; norm_num
lemma ωc_nmem : ωc ∉ R2 := by simp [ωc, R2, Set.mem_prod]

lemma σB_sets {t : Set Ω} (ht : MeasurableSet[σB] t) : t = ∅ ∨ t = R2 ∨ t = R2ᶜ ∨ t = Set.univ :=
  MeasureTheory.measurableSet_generateFrom_singleton_iff.mp ht

/-- A `σ(B)`-measurable set containing one point of `B` (resp. `Bᶜ`) contains all of it. -/
lemma σB_const {t : Set Ω} (ht : MeasurableSet[σB] t) {ω ω' : Ω} (hω : ω ∈ t)
    (h : (ω ∈ R2 ∧ ω' ∈ R2) ∨ (ω ∉ R2 ∧ ω' ∉ R2)) : ω' ∈ t := by
  rcases σB_sets ht with rfl | rfl | rfl | rfl
  · exact absurd hω (Set.notMem_empty _)
  · rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd hω h
  · rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h hω
    · exact h
  · exact Set.mem_univ _

lemma stop_form {ℓ : Ω → L3.Lvl} (hℓ : IsStopLevel F'.F ℓ) :
    (∀ ω, ℓ ω = if ω ∈ R2 then ℓ ωB else ℓ ωc) ∧ (ℓ ωB = a0 ↔ ℓ ωc = a0) := by
  have hσ : ∀ i, MeasurableSet[σB] {ω | ℓ ω ≤ i} := fun i => F'seq_le_σB i _ (measurableSet_stop_le hℓ i)
  have key : ∀ ω ω', ((ω ∈ R2 ∧ ω' ∈ R2) ∨ (ω ∉ R2 ∧ ω' ∉ R2)) → ℓ ω' ≤ ℓ ω := fun ω ω' h =>
    σB_const (hσ (ℓ ω)) (show ℓ ω ≤ ℓ ω from le_rfl) h
  refine ⟨fun ω => ?_, ?_⟩
  · by_cases hω : ω ∈ R2
    · rw [if_pos hω]
      exact le_antisymm (key ωB ω (Or.inl ⟨ωB_mem, hω⟩)) (key ω ωB (Or.inl ⟨hω, ωB_mem⟩))
    · rw [if_neg hω]
      exact le_antisymm (key ωc ω (Or.inr ⟨ωc_nmem, hω⟩)) (key ω ωc (Or.inr ⟨hω, ωc_nmem⟩))
  · have h0 : MeasurableSet[(⊥ : MeasurableSpace Ω)] {ω | ℓ ω ≤ a0} := by
      have := measurableSet_stop_le hℓ a0
      have e : F'.F a0 = ⊥ := by show F'seq a0 = ⊥; unfold F'seq; rw [if_pos (by simp)]
      rwa [e] at this
    rw [MeasurableSpace.measurableSet_bot_iff] at h0
    have hle0 : ∀ x : L3.Lvl, x ≤ a0 ↔ x = a0 := fun x => by
      rw [lvl_le_iff]; rcases lvl_cases x with rfl | rfl | rfl
      · simp
      · simp only [a1_val, a0_val]; exact ⟨fun h => by norm_num at h, fun h => absurd h a0_ne_a1.symm⟩
      · simp only [a2_val, a0_val]; exact ⟨fun h => by norm_num at h, fun h => absurd h a0_ne_a2.symm⟩
    constructor
    · intro hB
      rcases h0 with h0 | h0
      · exfalso; have : ωB ∈ {ω | ℓ ω ≤ a0} := (hle0 _).2 hB; rw [h0] at this; exact this
      · have : ωc ∈ {ω | ℓ ω ≤ a0} := by rw [h0]; trivial
        exact (hle0 _).1 this
    · intro hc
      rcases h0 with h0 | h0
      · exfalso; have : ωc ∈ {ω | ℓ ω ≤ a0} := (hle0 _).2 hc; rw [h0] at this; exact this
      · have : ωB ∈ {ω | ℓ ω ≤ a0} := by rw [h0]; trivial
        exact (hle0 _).1 this

lemma J_piece (w : StatePayoff) (a b : L3.Lvl) :
    J M3 w (fun ω => if ω ∈ R2 then a else b) =
      1/4 * w.good b + 2/3 * w.bad a + 1/12 * w.bad b := by
  have e : rv M3 w (fun ω => if ω ∈ R2 then a else b) = fun ω =>
      R1.indicator (fun _ => w.good b) ω + R2.indicator (fun _ => w.bad a) ω +
        R3.indicator (fun _ => w.bad b) ω := by
    ext ω
    by_cases h1 : ω.1 < 1/4
    · have hR2 : ω ∉ R2 := fun h => absurd (Set.mem_prod.1 h).1 (not_le.mpr h1)
      have hR1 : ω ∈ R1 := Set.mem_prod.2 ⟨h1, trivial⟩
      have hR3 : ω ∉ R3 := fun h => absurd (Set.mem_prod.1 h).1 (not_le.mpr h1)
      simp only [rv, StatePayoff.ind, M3, θ3, if_pos h1, if_neg hR2, Set.indicator_of_mem hR1,
        Set.indicator_of_notMem hR2, Set.indicator_of_notMem hR3]
      ring
    · have h1' : 1/4 ≤ ω.1 := le_of_not_gt h1
      have hR1 : ω ∉ R1 := fun h => h1 (Set.mem_prod.1 h).1
      by_cases h2 : ω.2 < 8/9
      · have hR2 : ω ∈ R2 := Set.mem_prod.2 ⟨h1', h2⟩
        have hR3 : ω ∉ R3 := fun h => absurd (Set.mem_prod.1 h).2 (not_le.mpr h2)
        simp only [rv, StatePayoff.ind, M3, θ3, if_neg h1, if_pos hR2, Set.indicator_of_mem hR2,
          Set.indicator_of_notMem hR1, Set.indicator_of_notMem hR3]
        ring
      · have hR2 : ω ∉ R2 := fun h => h2 (Set.mem_prod.1 h).2
        have hR3 : ω ∈ R3 := Set.mem_prod.2 ⟨h1', le_of_not_gt h2⟩
        simp only [rv, StatePayoff.ind, M3, θ3, if_neg h1, if_neg hR2, Set.indicator_of_mem hR3,
          Set.indicator_of_notMem hR1, Set.indicator_of_notMem hR2]
        ring
  unfold J
  rw [e, integral_add ((integrable_const _).indicator R1_meas |>.add
      ((integrable_const _).indicator R2_meas)) ((integrable_const _).indicator R3_meas),
    integral_add ((integrable_const _).indicator R1_meas) ((integrable_const _).indicator R2_meas),
    integral_indicator_const _ R1_meas, integral_indicator_const _ R2_meas,
    integral_indicator_const _ R3_meas]
  change P3.real R1 • _ + P3.real R2 • _ + P3.real R3 • _ = _
  rw [P_R1, P_R2, P_R3]; simp only [smul_eq_mul]

lemma f3_good_vals (l : L3.Lvl) : f3.good l = if l = a0 then 0 else if l = a1 then 3 else 4 := by
  rcases lvl_cases l with rfl | rfl | rfl
  · simp [f3, StatePayoff.comp, M3, v3, g3]
  · rw [if_neg (fun h => by have := congrArg Subtype.val h; norm_num [a0, a1] at this), if_pos rfl]
    simp only [f3, StatePayoff.comp, M3, v3, g3, Function.comp, a1_val]; norm_num [max_def]
  · rw [if_neg a0_ne_a2.symm, if_neg a1_ne_a2.symm]
    simp only [f3, StatePayoff.comp, M3, v3, g3, Function.comp, a2_val]; norm_num [max_def]

lemma f3_bad_vals (l : L3.Lvl) : f3.bad l = if l = a0 then 0 else if l = a1 then -1 else -4 := by
  rcases lvl_cases l with rfl | rfl | rfl
  · simp [f3, StatePayoff.comp, M3, v3, g3]
  · rw [if_neg (fun h => by have := congrArg Subtype.val h; norm_num [a0, a1] at this), if_pos rfl]
    simp only [f3, StatePayoff.comp, M3, v3, g3, Function.comp, a1_val]; norm_num [max_def]
  · rw [if_neg a0_ne_a2.symm, if_neg a1_ne_a2.symm]
    simp only [f3, StatePayoff.comp, M3, v3, g3, Function.comp, a2_val]; norm_num [max_def]


noncomputable def ℓB : Ω → L3.Lvl := fun ω => if ω ∈ R2 then a1 else a2

lemma F'_a1 : F'.F a1 = σB := by show F'seq a1 = σB; unfold F'seq; rw [if_neg (by simp)]

lemma ℓB_stop : IsStopLevel F'.F ℓB := by
  rw [isStopLevel_iff]
  intro i
  rcases lvl_cases i with rfl | rfl | rfl
  · have : {ω | ℓB ω ≤ a0} = ∅ := by
      ext ω; simp only [ℓB, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> rw [lvl_le_iff] <;> simp
    rw [this]; exact @MeasurableSet.empty _ (F'.F a0)
  · have : {ω | ℓB ω ≤ a1} = R2 := by
      ext ω; simp only [ℓB, Set.mem_setOf_eq]
      split_ifs with h
      · simp [h]
      · simp only [h, iff_false]; rw [lvl_le_iff]; simp
    rw [this, F'_a1]; exact MeasurableSpace.measurableSet_generateFrom rfl
  · have : {ω | ℓB ω ≤ a2} = Set.univ := by ext ω; simp [le_a2]
    rw [this]; exact @MeasurableSet.univ _ (F'.F a2)

lemma J_f3_piece (a b : L3.Lvl) (hab : a = a0 ↔ b = a0) :
    J M3 f3 (fun ω => if ω ∈ R2 then a else b) ≤ 0 ∧
      (J M3 f3 (fun ω => if ω ∈ R2 then a else b) = 0 → a ≠ a2) := by
  rw [J_piece, f3_good_vals, f3_bad_vals, f3_bad_vals]
  rcases lvl_cases a with rfl | rfl | rfl <;> rcases lvl_cases b with rfl | rfl | rfl <;>
    simp only [a0_ne_a1, a0_ne_a2, a1_ne_a2, a0_ne_a1.symm, a0_ne_a2.symm, a1_ne_a2.symm,
      if_true, if_false, true_iff, iff_true, iff_false, ne_eq, not_true, not_false_eq_true] at hab ⊢ <;>
    norm_num

lemma ℓB_opt : IsOpt S3 F' f3 φ3 ℓB := by
  refine ⟨ℓB_stop, fun ℓ' hℓ' => ?_⟩
  rw [agentObj_φ3 F' hℓ', agentObj_φ3 F' ℓB_stop, EReal.coe_le_coe_iff]
  obtain ⟨hf, hab⟩ := stop_form hℓ'
  have e : ℓ' = fun ω => if ω ∈ R2 then ℓ' ωB else ℓ' ωc := funext hf
  have h0 : J M3 f3 ℓB = 0 := by
    unfold ℓB; rw [J_piece, f3_good_vals, f3_bad_vals, f3_bad_vals]
    simp only [a0_ne_a1.symm, a0_ne_a2.symm, a1_ne_a2.symm, if_true, if_false]; norm_num
  rw [h0, e]; exact (J_f3_piece _ _ hab).1

lemma ℓB_lstar : IsLStar S3 F' f3 φ3 ℓB := by
  refine ⟨ℓB_opt, fun ℓ' hℓ' => ae_of_all _ fun ω => ?_⟩
  have hopt := hℓ'.2 ℓB ℓB_stop
  rw [agentObj_φ3 F' hℓ'.1, agentObj_φ3 F' ℓB_stop, EReal.coe_le_coe_iff] at hopt
  obtain ⟨hf, hab⟩ := stop_form hℓ'.1
  have e : ℓ' = fun ω => if ω ∈ R2 then ℓ' ωB else ℓ' ωc := funext hf
  have h0 : J M3 f3 ℓB = 0 := by
    unfold ℓB; rw [J_piece, f3_good_vals, f3_bad_vals, f3_bad_vals]
    simp only [a0_ne_a1.symm, a0_ne_a2.symm, a1_ne_a2.symm, if_true, if_false]; norm_num
  rw [e] at hopt
  have hJ := J_f3_piece _ _ hab
  have hz : J M3 f3 (fun ω => if ω ∈ R2 then ℓ' ωB else ℓ' ωc) = 0 := le_antisymm hJ.1 (h0 ▸ hopt)
  have hne := hJ.2 hz
  rw [hf ω]; unfold ℓB
  split_ifs
  · rw [lvl_le_iff]; rcases lvl_cases (ℓ' ωB) with h | h | h
    · rw [h]; simp
    · rw [h]
    · exact absurd h hne
  · exact le_a2 _

lemma v3_good_a2 : v3.good a2 = 2 := by simp only [v3, a2_val]; norm_num
lemma v3_bad_a1 : v3.bad a1 = -1 := by simp only [v3, a1_val]; norm_num
lemma v3_bad_a2 : v3.bad a2 = -4 := by simp only [v3, a2_val]; norm_num

lemma outcome_F' : outcome S3 F' f3 φ3 = -1/2 := by
  rw [outcome_eq F' ℓB_lstar]
  unfold ℓB
  rw [J_piece]
  show 1/4 * v3.good a2 + 2/3 * v3.bad a1 + 1/12 * v3.bad a2 = -1/2
  rw [v3_good_a2, v3_bad_a1, v3_bad_a2]; norm_num

end T4Counter

open RobustTechReg in
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace},
    (∀ S : Setting M L, NoPrincipalLearning S → ∀ u ∈ AgentPrefs M.v,
      ∀ φ : L.Lvl → Ω → EReal, InPhi_v2 S φ →
      ∀ g : ℝ → ℝ, StrictMono g → ConvexOn ℝ Set.univ g →
      (∀ (l : L.Lvl) (ω : Ω), ((u.good l : ℝ) : EReal) - φ l ω = ((g (M.v.good l) : ℝ) : EReal) ∧
        ((u.bad l : ℝ) : EReal) - φ l ω = ((g (M.v.bad l) : ℝ) : EReal)) →
      Monotone (woPath (M.v.comp g) L M.prior) →
      M.prior ≤ woPath (M.v.comp g) L M.prior L.bot →
      (∀ l, ContinuousWithinAt (woPath (M.v.comp g) L M.prior) (Set.Ici l) l) →
      ∃ F : Learning S, InducesWeakOptimism S F (M.v.comp g) ∧
        ∀ F' : Learning S, outcome S F u φ ≤ outcome S F' u φ) ∧
    (0 < M.prior → M.prior < 1 →
      ∀ Ls : ℝ → TechSpace, (∀ x, 0 < x → (Ls x).top = x) →
      ∀ S : (x : ℝ) → Setting M (Ls x), (∀ x, NoPrincipalLearning (S x)) →
      ∀ φ : (x : ℝ) → (Ls x).Lvl → Ω → EReal, (∀ x, InPhi_v2 (S x) (φ x)) →
      (∀ x, ¬ ImposesHardLimit (S x) (φ x)) →
      Tendsto (fun x => |M.v.bad x / M.v.good x|) atTop atTop →
      Tendsto (fun x => worstD (S x) (φ x)) atTop (𝓝 ⊥))) := by
  intro h
  obtain ⟨F, hWO, hmin⟩ := (@h T4Counter.Ω _ T4Counter.M3 T4Counter.L3).1 T4Counter.S3
    T4Counter.S3_noLearning T4Counter.f3 T4Counter.f3_prefs T4Counter.φ3 T4Counter.φ3_inPhi
    T4Counter.g3 T4Counter.g3_strictMono T4Counter.g3_convex T4Counter.hid T4Counter.wo_mono
    T4Counter.wo_bot T4Counter.wo_rc
  have h1 := hmin T4Counter.F'
  rw [T4Counter.outcome_wo F hWO, T4Counter.outcome_F'] at h1
  norm_num at h1
