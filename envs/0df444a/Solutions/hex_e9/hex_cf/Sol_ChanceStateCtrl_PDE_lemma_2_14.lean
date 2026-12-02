-- Prove2me | solution 1 for ChanceStateCtrl.PDE.lemma_2_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:36:55.651591+00:00
-- url     : https://prove2.me/submissions/f9998ce3-8697-46a4-a4a5-09cdf6e72f94

import Mathlib
import Definitions.hex_01.hex_bd.Def_ChanceStateCtrl_PDE_Setting
import Definitions.hex_27.hex_ca.Def_ChanceStateCtrl_PDE_Model

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
open ChanceStateCtrl.PDE

set_option linter.unusedSectionVars false
set_option linter.deprecated false




namespace L214

section Basic

variable {d m : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure D)]
  (Ainv : L2 D →L[ℝ] C(closure D, ℝ)) (f₀ : L2 D) (φ : Fin m → L2 D)

lemma stateS_eq (u : L2 D) (z : EuclideanSpace ℝ (Fin m)) (x : closure D) :
    stateS Ainv f₀ φ u z x = stateS Ainv f₀ φ u 0 x + stateP Ainv φ 0 z x := by
  simp [stateS, stateP, map_add, map_sum, map_smul]

lemma stateP_smul (r : ℝ) (z : EuclideanSpace ℝ (Fin m)) (x : closure D) :
    stateP Ainv φ 0 (r • z) x = r * stateP Ainv φ 0 z x := by
  simp [stateP, Finset.mul_sum, mul_assoc]

lemma stateS_add (u k : L2 D) (x : closure D) :
    stateS Ainv f₀ φ (u + k) 0 x = stateS Ainv f₀ φ u 0 x + Ainv k x := by
  simp [stateS, map_add]; ring

lemma inner_ux (x : closure D) (k : L2 D) : inner ℝ (ux Ainv x) k = Ainv k x := by
  simp [ux, InnerProductSpace.toDual_symm_apply]

lemma Ainv_apply_le (k : L2 D) (x : closure D) : |Ainv k x| ≤ ‖Ainv‖ * ‖k‖ :=
  ((Ainv k).norm_coe_le_norm x).trans (Ainv.le_opNorm k)

lemma stateS_close (u u' : L2 D) (x : closure D) :
    |stateS Ainv f₀ φ u' 0 x - stateS Ainv f₀ φ u 0 x| ≤ ‖Ainv‖ * ‖u' - u‖ := by
  have := stateS_add Ainv f₀ φ u (u' - u) x
  rw [add_sub_cancel] at this
  rw [this, add_sub_cancel_left]
  exact Ainv_apply_le Ainv _ x

lemma gPDE_nonpos_iff [Nonempty (closure D)] (α : ℝ) (u : L2 D) (z : EuclideanSpace ℝ (Fin m)) :
    gPDE Ainv f₀ φ α u z ≤ 0 ↔ ∀ x, stateS Ainv f₀ φ u z x ≤ α := by
  have hb : BddAbove (Set.range fun x : closure D => stateS Ainv f₀ φ u z x) :=
    (isCompact_range (stateS Ainv f₀ φ u z).continuous).bddAbove
  simp only [gPDE, sub_nonpos]
  exact ciSup_le_iff hb

lemma feasSet_eq [Nonempty (closure D)] (α : ℝ) (u : L2 D) (w : EuclideanSpace ℝ (Fin m)) :
    {r : ℝ | 0 ≤ r ∧ gPDE Ainv f₀ φ α u (r • w) ≤ 0} =
      {r : ℝ | 0 ≤ r ∧ ∀ x, stateS Ainv f₀ φ u 0 x + r * stateP Ainv φ 0 w x ≤ α} := by
  ext r
  simp only [Set.mem_setOf_eq, gPDE_nonpos_iff, stateS_eq Ainv f₀ φ u (r • w), stateP_smul]

end Basic

/-- Structure of the feasible set of radii. -/
lemma feas_struct {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (Y π : C(X, ℝ)) (α : ℝ) (hY : ∀ x, Y x < α) (x0 : X) (hx0 : 0 < π x0) :
    ∃ R : ℝ, 0 < R ∧ {r : ℝ | 0 ≤ r ∧ ∀ x, Y x + r * π x ≤ α} = Set.Icc 0 R ∧
      ∃ x, 0 < π x ∧ Y x + R * π x = α := by
  set S := {r : ℝ | 0 ≤ r ∧ ∀ x, Y x + r * π x ≤ α} with hS
  have hbdd : BddAbove S := ⟨(α - Y x0) / π x0, fun r hr => by
      rw [le_div_iff₀ hx0]; linarith [hr.2 x0]⟩
  have h0 : (0:ℝ) ∈ S := ⟨le_rfl, fun x => by simpa using (hY x).le⟩
  have hclosed : IsClosed S := by
    have : S = Set.Ici 0 ∩ ⋂ x, {r : ℝ | Y x + r * π x ≤ α} := by
      ext r; simp [hS]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const)
  set R := sSup S with hRdef
  have hRS : R ∈ S := hclosed.csSup_mem ⟨0, h0⟩ hbdd
  have hdown : ∀ r ∈ S, ∀ r', 0 ≤ r' → r' ≤ r → r' ∈ S := by
    intro r hr r' h0' hr'
    refine ⟨h0', fun x => ?_⟩
    rcases le_or_gt 0 (π x) with hp | hp
    · nlinarith [hr.2 x]
    · nlinarith [hY x]
  have hSeq : S = Set.Icc 0 R := by
    ext r; constructor
    · intro hr; exact ⟨hr.1, le_csSup hbdd hr⟩
    · intro hr; exact hdown R hRS r hr.1 hr.2
  obtain ⟨x1, -, hx1⟩ := (isCompact_univ (X := X)).exists_isMaxOn Set.univ_nonempty
    (show Continuous fun x => Y x + R * π x by fun_prop).continuousOn
  have hle : Y x1 + R * π x1 ≤ α := hRS.2 x1
  have heq : Y x1 + R * π x1 = α := by
    by_contra hne
    have hlt : Y x1 + R * π x1 < α := lt_of_le_of_ne hle hne
    set δ := (α - (Y x1 + R * π x1)) / (‖π‖ + 1) with hδ
    have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
    have hmem : R + δ ∈ S := by
      refine ⟨by linarith [hRS.1], fun x => ?_⟩
      have h1 : Y x + R * π x ≤ Y x1 + R * π x1 := hx1 (Set.mem_univ x)
      have h2 : π x ≤ ‖π‖ := (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using π.norm_coe_le_norm x)
      have h3 : δ * (‖π‖ + 1) = α - (Y x1 + R * π x1) := by
        rw [hδ]; field_simp
      nlinarith
    have := le_csSup hbdd hmem
    linarith
  have hRpos' : 0 < R * π x1 := by linarith [hY x1]
  have hR0 : 0 ≤ R := hRS.1
  have hpi : 0 < π x1 := by
    by_contra h; push_neg at h; nlinarith
  have hRpos : 0 < R := by
    by_contra h; push_neg at h; nlinarith
  exact ⟨R, hRpos, hSeq, x1, hpi, heq⟩

lemma biSup_Icc_ofReal (R : ℝ) (hR : 0 ≤ R) :
    (⨆ r ∈ Set.Icc (0:ℝ) R, ENNReal.ofReal r) = ENNReal.ofReal R :=
  le_antisymm (iSup₂_le fun _ hr => ENNReal.ofReal_le_ofReal hr.2)
    (le_iSup₂_of_le R ⟨hR, le_rfl⟩ le_rfl)

end L214




namespace L214

/-- The chi cumulative distribution function. -/
noncomputable def Feta (m : ℕ) (t : ℝ) : ℝ := (chiLaw m (Set.Icc 0 t)).toReal

lemma chiConst_nonneg (m : ℕ) : 0 ≤ chiConst m := by
  unfold chiConst
  refine inv_nonneg.2 (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

lemma chiDensity_nonneg (m : ℕ) (t : ℝ) : 0 ≤ chiDensity m t := by
  unfold chiDensity
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (chiConst_nonneg m) (pow_nonneg h _)) (Real.exp_pos _).le
  · exact le_rfl

lemma chiDensity_contOn (m : ℕ) : ContinuousOn (chiDensity m) (Set.Ici 0) := by
  have hc : Continuous fun t : ℝ => chiConst m * t ^ (m - 1) * Real.exp (-t ^ 2 / 2) := by
    fun_prop
  refine hc.continuousOn.congr fun t ht => ?_
  simp [chiDensity, if_pos (Set.mem_Ici.1 ht)]

lemma chiDensity_contAt (m : ℕ) (t : ℝ) (ht : 0 < t) : ContinuousAt (chiDensity m) t :=
  (chiDensity_contOn m).continuousAt (Ici_mem_nhds ht)

lemma chiDensity_ii (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (chiDensity m) volume a b := by
  refine ((chiDensity_contOn m).mono ?_).intervalIntegrable
  intro x hx
  rw [Set.uIcc] at hx
  exact Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)

lemma Feta_eq (m : ℕ) (t : ℝ) (ht : 0 ≤ t) : Feta m t = ∫ x in (0:ℝ)..t, chiDensity m x := by
  have hint : IntegrableOn (chiDensity m) (Set.Icc 0 t) :=
    ((chiDensity_contOn m).mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  rw [Feta, chiLaw, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (chiDensity_nonneg m)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ => chiDensity_nonneg m x),
    intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

lemma Feta_sub (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Feta m b - Feta m a = ∫ x in a..b, chiDensity m x := by
  rw [Feta_eq m b hb, Feta_eq m a ha]
  exact intervalIntegral.integral_interval_sub_left (chiDensity_ii m 0 b le_rfl hb)
    (chiDensity_ii m 0 a le_rfl ha)

lemma Feta_mono (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : Feta m a ≤ Feta m b := by
  have := Feta_sub m a b ha (ha.trans hab)
  have h2 : 0 ≤ ∫ x in a..b, chiDensity m x :=
    intervalIntegral.integral_nonneg hab fun x _ => chiDensity_nonneg m x
  linarith

/-- Local linearization of the chi CDF at a positive point. -/
lemma Feta_approx (m : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, |a - ρ| < δ → |b - ρ| < δ →
      |Feta m b - Feta m a - chiDensity m ρ * (b - a)| ≤ ε * |b - a| := by
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.continuousAt_iff.1 (chiDensity_contAt m ρ hρ) ε hε
  refine ⟨min δ0 ρ, lt_min hδ0 hρ, fun a b ha hb => ?_⟩
  have ha0 : 0 ≤ a := by
    have := (abs_lt.1 ha).1; have := min_le_right δ0 ρ; linarith
  have hb0 : 0 ≤ b := by
    have := (abs_lt.1 hb).1; have := min_le_right δ0 ρ; linarith
  rw [Feta_sub m a b ha0 hb0]
  have hii := chiDensity_ii m a b ha0 hb0
  have heq : (∫ x in a..b, chiDensity m x) - chiDensity m ρ * (b - a) =
      ∫ x in a..b, (chiDensity m x - chiDensity m ρ) := by
    rw [intervalIntegral.integral_sub hii intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
  rw [heq]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε)
    (f := fun x => chiDensity m x - chiDensity m ρ) (fun x hx => by
      have hx' : x ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hx
      have hxd : dist x ρ < δ0 := by
        rw [Real.dist_eq]
        rw [Set.mem_uIcc] at hx'
        have h1 := abs_lt.1 ha; have h2 := abs_lt.1 hb
        have := min_le_left δ0 ρ
        rw [abs_lt]
        rcases hx' with h | h <;> constructor <;> linarith [h.1, h.2]
      have := hδ hxd
      rw [Real.dist_eq] at this
      simpa [Real.norm_eq_abs] using this.le)
  simpa [Real.norm_eq_abs] using this

end L214




namespace L214

/-- Abstract setting for the radius function near `ub`. -/
structure Setup {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [TopologicalSpace X]
    [CompactSpace X] (A : U →L[ℝ] C(X, ℝ)) (Y : U → C(X, ℝ)) (π : C(X, ℝ)) (α : ℝ)
    (R : U → ℝ) (ub : U) (δ0 : ℝ) : Prop where
  hY : ∀ u k x, Y (u + k) x = Y u x + A k x
  hδ0 : 0 < δ0
  hN : ∀ u ∈ Metric.ball ub δ0, ∀ x, Y u x < α
  hR : ∀ u ∈ Metric.ball ub δ0, {r : ℝ | 0 ≤ r ∧ ∀ x, Y u x + r * π x ≤ α} = Set.Icc 0 (R u)
  hMu : ∀ u ∈ Metric.ball ub δ0, ∃ x, 0 < π x ∧ Y u x + R u * π x = α

section Abstract

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [TopologicalSpace X]
  [CompactSpace X] {A : U →L[ℝ] C(X, ℝ)} {Y : U → C(X, ℝ)} {π : C(X, ℝ)} {α : ℝ}
  {R : U → ℝ} {ub : U} {δ0 : ℝ}

lemma A_le (A : U →L[ℝ] C(X, ℝ)) (k : U) (x : X) : |A k x| ≤ ‖A‖ * ‖k‖ :=
  ((A k).norm_coe_le_norm x).trans (A.le_opNorm k)

lemma pi_le (π : C(X, ℝ)) (x : X) : |π x| ≤ ‖π‖ := by
  simpa [Real.norm_eq_abs] using π.norm_coe_le_norm x

namespace Setup

variable (S : Setup A Y π α R ub δ0)
include S

lemma ub_mem : ub ∈ Metric.ball ub δ0 := Metric.mem_ball_self S.hδ0

lemma Y_sub (u u' : U) (x : X) : Y u' x = Y u x + A (u' - u) x := by
  have := S.hY u (u' - u) x
  rwa [add_sub_cancel] at this

lemma Y_close (u u' : U) (x : X) : |Y u' x - Y u x| ≤ ‖A‖ * ‖u' - u‖ := by
  rw [S.Y_sub u u' x, add_sub_cancel_left]; exact A_le A _ x

lemma R_mem (u : U) (hu : u ∈ Metric.ball ub δ0) :
    0 ≤ R u ∧ ∀ x, Y u x + R u * π x ≤ α := by
  have h0 : (0:ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∀ x, Y u x + r * π x ≤ α} :=
    ⟨le_rfl, fun x => by simpa using (S.hN u hu x).le⟩
  rw [S.hR u hu] at h0
  have : R u ∈ Set.Icc 0 (R u) := ⟨h0.1.trans h0.2, le_rfl⟩
  rw [← S.hR u hu] at this
  exact this

lemma le_R (u : U) (hu : u ∈ Metric.ball ub δ0) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ x, Y u x + r * π x ≤ α) : r ≤ R u := by
  have : r ∈ {r : ℝ | 0 ≤ r ∧ ∀ x, Y u x + r * π x ≤ α} := ⟨hr0, hr⟩
  rw [S.hR u hu] at this
  exact this.2

/-- Inequality (i): the radius at `u''` is controlled through an active point of `u'`. -/
lemma R_ineq (u' u'' : U) (hu'' : u'' ∈ Metric.ball ub δ0) (x' : X)
    (hact : Y u' x' + R u' * π x' = α) :
    R u'' * π x' ≤ R u' * π x' - A (u'' - u') x' := by
  have h1 := (S.R_mem u'' hu'').2 x'
  rw [S.Y_sub u' u'' x'] at h1
  linarith

/-- An active point of `ub` with positive `π` exists. -/
lemma Mne : ∃ x, 0 < π x ∧ Y ub x + R ub * π x = α := S.hMu ub S.ub_mem

lemma R_pos : 0 < R ub := by
  obtain ⟨x, hx, hact⟩ := S.Mne
  have h1 := S.hN ub S.ub_mem x
  have h2 : 0 < R ub * π x := by linarith
  have h3 := (S.R_mem ub S.ub_mem).1
  by_contra h; push_neg at h
  have : R ub = 0 := le_antisymm h h3
  rw [this, zero_mul] at h2; exact lt_irrefl _ h2

/-- Membership in `M*` only needs the activity equation. -/
lemma act_pi_pos (x : X) (hact : Y ub x + R ub * π x = α) : 0 < π x := by
  have h1 := S.hN ub S.ub_mem x
  have h2 : 0 < R ub * π x := by linarith
  exact pos_of_mul_pos_right h2 (S.R_pos).le

lemma ball_ev : ∀ᶠ u in 𝓝 ub, u ∈ Metric.ball ub δ0 := Metric.ball_mem_nhds ub S.hδ0

lemma Y_ev (η : ℝ) (hη : 0 < η) : ∀ᶠ u in 𝓝 ub, ∀ x, |Y u x - Y ub x| < η := by
  have h : ∀ᶠ u in 𝓝 ub, ‖A‖ * ‖u - ub‖ < η := by
    have hc : Continuous fun u => ‖A‖ * ‖u - ub‖ := by fun_prop
    have := hc.tendsto ub
    simp only [sub_self, norm_zero, mul_zero] at this
    exact this.eventually (gt_mem_nhds hη)
  filter_upwards [h] with u hu x
  exact (S.Y_close ub u x).trans_lt hu

/-- Continuity of the radius at `ub`. -/
lemma R_tendsto : Tendsto R (𝓝 ub) (𝓝 (R ub)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨xs, hxs, hacts⟩ := S.Mne
  -- upper bound
  have hup : ∀ᶠ u in 𝓝 ub, R u < R ub + ε := by
    set r := R ub + ε / 2 with hr
    have hgt : α < Y ub xs + r * π xs := by
      have : Y ub xs + r * π xs = α + ε / 2 * π xs := by rw [← hacts]; ring
      rw [this]; have := mul_pos (half_pos hε) hxs; linarith
    filter_upwards [S.Y_ev _ (sub_pos.2 hgt), S.ball_ev] with u hu hub
    have h1 := (abs_lt.1 (hu xs)).1
    by_contra hcon; push_neg at hcon
    have hrR : r ≤ R u := by rw [hr]; linarith
    have hfe : r ∈ Set.Icc 0 (R u) := ⟨by have := S.R_pos; positivity, hrR⟩
    rw [← S.hR u hub] at hfe
    have := hfe.2 xs
    linarith
  -- lower bound
  have hlow : ∀ᶠ u in 𝓝 ub, R ub - ε < R u := by
    by_cases hcase : R ub - ε / 2 ≤ 0
    · filter_upwards [S.ball_ev] with u hu
      have := (S.R_mem u hu).1; linarith
    · push_neg at hcase
      set r := R ub - ε / 2 with hr
      have hpt : ∀ x, Y ub x + r * π x < α := by
        intro x
        have h1 := (S.R_mem ub S.ub_mem).2 x
        have h2 := S.hN ub S.ub_mem x
        rcases le_or_gt (π x) 0 with hp | hp
        · nlinarith
        · have : r * π x < R ub * π x := by
            apply mul_lt_mul_of_pos_right _ hp; rw [hr]; linarith
          linarith
      haveI : Nonempty X := ⟨xs⟩
      obtain ⟨x1, -, hx1⟩ := (isCompact_univ (X := X)).exists_isMinOn Set.univ_nonempty
        (show Continuous fun x => α - (Y ub x + r * π x) by fun_prop).continuousOn
      set η := α - (Y ub x1 + r * π x1)
      have hη : 0 < η := by have := hpt x1; simp only [η]; linarith
      filter_upwards [S.Y_ev η hη, S.ball_ev] with u hu hub
      have hr : r ≤ R u := by
        refine S.le_R u hub r hcase.le fun x => ?_
        have h1 := (abs_lt.1 (hu x)).2
        have h2 : η ≤ α - (Y ub x + r * π x) := hx1 (Set.mem_univ x)
        linarith
      linarith
  filter_upwards [hup, hlow] with u h1 h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Localization of active points (upper semicontinuity of the argmax). -/
lemma act_loc (h : U) (s : ℝ)
    (hs : ∀ x, Y ub x + R ub * π x = α → -A h x ≤ s * π x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u' in 𝓝 ub, ∀ x', Y u' x' + R u' * π x' = α → -A h x' < (s + ε) * π x' := by
  set C := {x : X | (s + ε) * π x ≤ -A h x} with hC
  have hCc : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
  have hneg : ∀ x ∈ C, Y ub x + R ub * π x - α < 0 := by
    intro x hx
    have h1 := (S.R_mem ub S.ub_mem).2 x
    rcases lt_or_eq_of_le h1 with h1 | h1
    · linarith
    · exfalso
      have hp := S.act_pi_pos x h1
      have h2 := hs x h1
      have h3 : (s + ε) * π x ≤ -A h x := hx
      nlinarith
  obtain ⟨η, hη, hηC⟩ : ∃ η > 0, ∀ x ∈ C, Y ub x + R ub * π x - α ≤ -η := by
    rcases C.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x1, hx1C, hx1⟩ := hCc.isCompact.exists_isMaxOn hne
        (show Continuous fun x => Y ub x + R ub * π x - α by fun_prop).continuousOn
      exact ⟨-(Y ub x1 + R ub * π x1 - α), by linarith [hneg x1 hx1C], fun x hx => by
        have h' : Y ub x + R ub * π x - α ≤ Y ub x1 + R ub * π x1 - α := hx1 hx
        linarith⟩
  have hRev : ∀ᶠ u in 𝓝 ub, |R u - R ub| * ‖π‖ < η / 2 := by
    have hc : Tendsto (fun u => |R u - R ub| * ‖π‖) (𝓝 ub) (𝓝 (|R ub - R ub| * ‖π‖)) :=
      ((S.R_tendsto.sub_const _).abs).mul_const _
    simp only [sub_self, abs_zero, zero_mul] at hc
    exact hc.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [S.Y_ev (η / 2) (half_pos hη), hRev] with u' hu' hR' x' hact
  by_contra hcon; push_neg at hcon
  have hx'C : x' ∈ C := hcon
  have h1 := hηC x' hx'C
  have h2 := (abs_lt.1 (hu' x')).2
  have h3 : |(R u' - R ub) * π x'| < η / 2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pi_le π x') (abs_nonneg _)) hR'
  have h4 := (abs_lt.1 h3).2
  nlinarith

/-- One-sided bound on the increments of the radius. -/
lemma R_incr (h : U) (s : ℝ)
    (hs : ∀ x, Y ub x + R ub * π x = α → -A h x ≤ s * π x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u' in 𝓝 ub, ∀ t : ℝ, 0 ≤ t → u' + t • h ∈ Metric.ball ub δ0 →
      R (u' + t • h) ≤ R u' + t * (s + ε) := by
  filter_upwards [S.act_loc h s hs ε hε, S.ball_ev] with u' hloc hu' t ht hu''
  obtain ⟨x', hpx, hact⟩ := S.hMu u' hu'
  have h1 := S.R_ineq u' (u' + t • h) hu'' x' hact
  rw [add_sub_cancel_left, map_smul] at h1
  have h2 := hloc x' hact
  have h3 : R (u' + t • h) * π x' ≤ (R u' + t * (s + ε)) * π x' := by
    have : -(t • A h) x' ≤ t * ((s + ε) * π x') := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      nlinarith
    nlinarith
  exact le_of_mul_le_mul_right h3 hpx

/-- Existence of a bound `s` for any direction. -/
lemma exists_bound (h : U) : ∃ s : ℝ, ∀ x, Y ub x + R ub * π x = α → -A h x ≤ s * π x := by
  set M := {x : X | Y ub x + R ub * π x = α}
  have hMc : IsClosed M := isClosed_eq (by fun_prop) continuous_const
  obtain ⟨x0, -, hx0⟩ := S.Mne
  obtain ⟨x1, hx1M, hx1⟩ := hMc.isCompact.exists_isMinOn ⟨x0, hx0⟩ π.continuous.continuousOn
  have hc0 : 0 < π x1 := S.act_pi_pos x1 hx1M
  refine ⟨‖A h‖ / π x1, fun x hx => ?_⟩
  have h1 : π x1 ≤ π x := hx1 hx
  have h2 : -A h x ≤ ‖A h‖ := by
    have := (A h).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (A h x)]
  have h3 : ‖A h‖ ≤ ‖A h‖ / π x1 * π x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  linarith

end Setup

end Abstract

end L214




namespace L214

section Abstract

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [TopologicalSpace X]
  [CompactSpace X] {A : U →L[ℝ] C(X, ℝ)} {Y : U → C(X, ℝ)} {π : C(X, ℝ)} {α : ℝ}
  {R : U → ℝ} {ub : U} {δ0 : ℝ}

lemma tendsto_shift (ub h : U) :
    Tendsto (fun q : U × ℝ => q.1 + q.2 • h) (𝓝 ub ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ub) := by
  have := (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0 : ℝ))).add
    (((tendsto_snd (f := 𝓝 ub) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).smul_const h)
  simpa using this

namespace Setup

variable (S : Setup A Y π α R ub δ0)
include S

/-- Two-sided control of the difference quotients of `e = F_η ∘ R`. -/
lemma core (m : ℕ) (e : U → ℝ) (he : ∀ u ∈ Metric.ball ub δ0, e u = Feta m (R u))
    (h : U) (s s' : ℝ) (hs : ∀ x, Y ub x + R ub * π x = α → -A h x ≤ s * π x)
    (hs' : ∀ x, Y ub x + R ub * π x = α → -A (-h) x ≤ s' * π x)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (ε' : ℝ) (hε' : 0 < ε') :
    ∀ᶠ q in 𝓝 ub ×ˢ 𝓝[>] (0 : ℝ),
      (e (q.1 + q.2 • h) - e q.1) / q.2 ≤
          chiDensity m (R ub) * (s + ε) + ε' * (|s| + |s'| + 2) ∧
        -(chiDensity m (R ub) * (s' + ε) + ε' * (|s| + |s'| + 2)) ≤
          (e (q.1 + q.2 • h) - e q.1) / q.2 := by
  set F := 𝓝 ub ×ˢ 𝓝[>] (0 : ℝ)
  have hsh := tendsto_shift ub h
  obtain ⟨δ, hδ, hδF⟩ := Feta_approx m (R ub) S.R_pos ε' hε'
  have hRc : ∀ᶠ u in 𝓝 ub, |R u - R ub| < δ := by
    have := S.R_tendsto
    rw [Metric.tendsto_nhds] at this
    filter_upwards [this δ hδ] with u hu
    rwa [Real.dist_eq] at hu
  have e1 : ∀ᶠ q : U × ℝ in F, q.1 ∈ Metric.ball ub δ0 :=
    (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually S.ball_ev
  have e2 : ∀ᶠ q in F, q.1 + q.2 • h ∈ Metric.ball ub δ0 := hsh.eventually S.ball_ev
  have e3 : ∀ᶠ q : U × ℝ in F, 0 < q.2 :=
    (tendsto_snd (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually self_mem_nhdsWithin
  have e4 : ∀ᶠ q : U × ℝ in F, ∀ t : ℝ, 0 ≤ t → q.1 + t • h ∈ Metric.ball ub δ0 →
      R (q.1 + t • h) ≤ R q.1 + t * (s + ε) :=
    (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually (S.R_incr h s hs ε hε)
  have e5 : ∀ᶠ q : U × ℝ in F, ∀ t : ℝ, 0 ≤ t → (q.1 + q.2 • h) + t • (-h) ∈ Metric.ball ub δ0 →
      R ((q.1 + q.2 • h) + t • (-h)) ≤ R (q.1 + q.2 • h) + t * (s' + ε) :=
    hsh.eventually (S.R_incr (-h) s' hs' ε hε)
  have e6 : ∀ᶠ q : U × ℝ in F, |R q.1 - R ub| < δ :=
    (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually hRc
  have e7 : ∀ᶠ q in F, |R (q.1 + q.2 • h) - R ub| < δ := hsh.eventually hRc
  filter_upwards [e1, e2, e3, e4, e5, e6, e7] with q h1 h2 h3 h4 h5 h6 h7
  set t := q.2
  set a := R q.1
  set b := R (q.1 + t • h)
  have hb : b ≤ a + t * (s + ε) := h4 t h3.le h2
  have ha : a ≤ b + t * (s' + ε) := by
    have := h5 t h3.le (by rwa [smul_neg, add_neg_cancel_right])
    rwa [smul_neg, add_neg_cancel_right] at this
  have hF := hδF a b h6 h7
  rw [he _ h1, he _ h2]
  set c := chiDensity m (R ub)
  have hc : 0 ≤ c := chiDensity_nonneg m _
  set B := |s| + |s'| + 2
  have hΔ : |b - a| ≤ t * B := by
    rw [abs_le]; constructor
    · have : s' + ε ≤ B := by
        have := le_abs_self s'; have := abs_nonneg s; simp only [B]; linarith
      nlinarith
    · have : s + ε ≤ B := by
        have := le_abs_self s; have := abs_nonneg s'; simp only [B]; linarith
      nlinarith
  have hF' := abs_le.1 hF
  constructor
  · rw [div_le_iff₀ h3]
    have : c * (b - a) ≤ c * (t * (s + ε)) := mul_le_mul_of_nonneg_left (by linarith) hc
    have : ε' * |b - a| ≤ ε' * (t * B) := mul_le_mul_of_nonneg_left hΔ hε'.le
    nlinarith
  · rw [le_div_iff₀ h3]
    have : c * (-(t * (s' + ε))) ≤ c * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hc
    have : ε' * |b - a| ≤ ε' * (t * B) := mul_le_mul_of_nonneg_left hΔ hε'.le
    nlinarith

/-- (L1): the upper bound on the Clarke directional derivative. -/
lemma clarke_upper (m : ℕ) (e : U → ℝ) (he : ∀ u ∈ Metric.ball ub δ0, e u = Feta m (R u))
    (h : U) (s : ℝ) (hs : ∀ x, Y ub x + R ub * π x = α → -A h x ≤ s * π x) :
    clarkeDir e ub h ≤ chiDensity m (R ub) * s := by
  obtain ⟨s', hs'⟩ := S.exists_bound (-h)
  set c := chiDensity m (R ub)
  have hc : 0 ≤ c := chiDensity_nonneg m _
  refine le_of_forall_pos_le_add fun η hη => ?_
  set B := |s| + |s'| + 2
  have hB : 0 < B := by positivity
  set ε := min 1 (η / (2 * (c + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  set ε' := η / (2 * B)
  have hε' : 0 < ε' := by positivity
  have hcore := S.core m e he h s s' hs hs' ε hε hε1 ε' hε'
  have hbound : c * (s + ε) + ε' * B ≤ c * s + η := by
    have h1 : c * ε ≤ η / 2 := by
      have : ε ≤ η / (2 * (c + 1)) := min_le_right _ _
      calc c * ε ≤ (c + 1) * (η / (2 * (c + 1))) := by
            apply mul_le_mul _ this hε.le (by linarith) ; linarith
        _ = η / 2 := by field_simp
    have h2 : ε' * B = η / 2 := by simp only [ε']; field_simp
    nlinarith
  unfold clarkeDir
  refine limsup_le_of_le ?_ ?_
  · exact isCoboundedUnder_le_of_eventually_le _ (hcore.mono fun q hq => hq.2)
  · exact hcore.mono fun q hq => hq.1.trans hbound

/-- (L2): the lower bound on the Clarke directional derivative at an active point. -/
lemma clarke_lower (m : ℕ) (e : U → ℝ) (he : ∀ u ∈ Metric.ball ub δ0, e u = Feta m (R u))
    (h : U) (x : X) (hact : Y ub x + R ub * π x = α) :
    -(chiDensity m (R ub) * (A h x / π x)) ≤ clarkeDir e ub h := by
  obtain ⟨s, hs⟩ := S.exists_bound h
  obtain ⟨s', hs'⟩ := S.exists_bound (-h)
  have hpx := S.act_pi_pos x hact
  set c := chiDensity m (R ub)
  set q := A h x / π x
  have hcore := S.core m e he h s s' hs hs' 1 one_pos le_rfl 1 one_pos
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝 ub ×ˢ 𝓝[>] (0 : ℝ))
      (fun p : U × ℝ => (e (p.1 + p.2 • h) - e p.1) / p.2) :=
    isBoundedUnder_of_eventually_le (hcore.mono fun p hp => hp.1)
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- the path `t ↦ (ub - t h, t)`
  have hpath : Tendsto (fun t : ℝ => (ub - t • h, t)) (𝓝[>] (0 : ℝ)) (𝓝 ub ×ˢ 𝓝[>] (0 : ℝ)) := by
    refine Tendsto.prodMk ?_ tendsto_id
    have : Tendsto (fun t : ℝ => ub - t • h) (𝓝 (0:ℝ)) (𝓝 (ub - (0:ℝ) • h)) :=
      (show Continuous fun t : ℝ => ub - t • h by fun_prop).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  set ε' := η / (|q| + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδF⟩ := Feta_approx m (R ub) S.R_pos ε' hε'
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -(c * q) - η ≤ (e ((ub - t • h) + t • h) - e (ub - t • h)) / t := by
    have g1 : ∀ᶠ t in 𝓝[>] (0:ℝ), ub - t • h ∈ Metric.ball ub δ0 :=
      (hpath.eventually (tendsto_fst.eventually S.ball_ev))
    have g2 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have g3 : ∀ᶠ t in 𝓝[>] (0:ℝ), |t * q| < δ := by
      have : Tendsto (fun t : ℝ => |t * q|) (𝓝 (0:ℝ)) (𝓝 (|0 * q|)) :=
        (show Continuous fun t : ℝ => |t * q| by fun_prop).tendsto 0
      simp only [zero_mul, abs_zero] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
    filter_upwards [g1, g2, g3] with t ht1 ht2 ht3
    rw [sub_add_cancel, he ub S.ub_mem, he _ ht1]
    have hRle : R (ub - t • h) ≤ R ub + t * q := by
      have h1 := S.R_ineq ub (ub - t • h) ht1 x hact
      rw [sub_sub_cancel_left, map_neg, map_smul] at h1
      simp only [ContinuousMap.neg_apply, ContinuousMap.smul_apply, smul_eq_mul] at h1
      have : R (ub - t • h) * π x ≤ (R ub + t * q) * π x := by
        simp only [q]; rw [add_mul, mul_assoc, div_mul_cancel₀ _ hpx.ne']; linarith
      exact le_of_mul_le_mul_right this hpx
    have hR0 := (S.R_mem _ ht1).1
    have hmono := Feta_mono m (R (ub - t • h)) (R ub + t * q) hR0 hRle
    have happ := hδF (R ub) (R ub + t * q) (by simpa using hδ)
      (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at happ
    have happ' := (abs_le.1 happ).2
    rw [le_div_iff₀ ht2]
    have habs : |t * q| ≤ t * (|q| + 1) := by
      rw [abs_mul, abs_of_pos ht2]; nlinarith [abs_nonneg q]
    have : ε' * |t * q| ≤ η * t := by
      calc ε' * |t * q| ≤ ε' * (t * (|q| + 1)) := mul_le_mul_of_nonneg_left habs hε'.le
        _ = η * t := by simp only [ε']; field_simp
    nlinarith
  have hfreq : ∃ᶠ p in 𝓝 ub ×ˢ 𝓝[>] (0 : ℝ),
      -(c * q) - η ≤ (e (p.1 + p.2 • h) - e p.1) / p.2 :=
    hpath.frequently hev.frequently
  have := le_limsup_of_frequently_le hfreq hbdd
  unfold clarkeDir
  linarith

end Setup

end Abstract

end L214




namespace L214

lemma radius_eq {d m : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure D)]
    [Nonempty (closure D)] (Ainv : L2 D →L[ℝ] C(closure D, ℝ)) (f₀ : L2 D) (φ : Fin m → L2 D)
    (α : ℝ) (Sigma : Matrix (Fin m) (Fin m) ℝ) (u : L2 D)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (R0 : ℝ) (hR0 : 0 ≤ R0)
    (hS : {r : ℝ | 0 ≤ r ∧ ∀ x, stateS Ainv f₀ φ u 0 x +
        r * stateP Ainv φ 0 (sigmaRoot Sigma (v : EuclideanSpace ℝ (Fin m))) x ≤ α} =
      Set.Icc 0 R0) :
    radius (gPDE Ainv f₀ φ α) Sigma u v = ENNReal.ofReal R0 := by
  simp only [radius]
  rw [feasSet_eq, hS]
  exact biSup_Icc_ofReal R0 hR0

theorem main {d m : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (hDne : D.Nonempty)
    [CompactSpace (closure D)] (Ainv : L2 D →L[ℝ] C(closure D, ℝ))
    (f₀ : L2 D) (φ : Fin m → L2 D) (α : ℝ)
    (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (ubar : L2 D) (h26 : ∀ x : closure D, stateS Ainv f₀ φ ubar 0 x < α)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (hv : radius (gPDE Ainv f₀ φ α) Sigma ubar v < ⊤) :
    clarkeSubdiffL2 (fun u => radialProb (gPDE Ainv f₀ φ α) Sigma u v) ubar =
      (-(chiDensity m (radius (gPDE Ainv f₀ φ α) Sigma ubar v).toReal)) •
        Kset Ainv f₀ φ α Sigma ubar v := by
  classical
  haveI : Nonempty (closure D) := by
    obtain ⟨x, hx⟩ := hDne; exact ⟨⟨x, subset_closure hx⟩⟩
  set w := sigmaRoot Sigma (v : EuclideanSpace ℝ (Fin m)) with hw
  set π := stateP Ainv φ 0 w with hπ
  set Y : L2 D → C(closure D, ℝ) := fun u => stateS Ainv f₀ φ u 0 with hYdef
  set R : L2 D → ℝ := fun u => (radius (gPDE Ainv f₀ φ α) Sigma u v).toReal with hRdef
  set e : L2 D → ℝ := fun u => radialProb (gPDE Ainv f₀ φ α) Sigma u v with hedef
  -- a point where `π > 0`
  have hx0 : ∃ x0, 0 < π x0 := by
    by_contra hcon
    push_neg at hcon
    apply (lt_top_iff_ne_top.1 hv)
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    simp only [radius]
    refine le_iSup₂_of_le (r : ℝ) ?_ (by simp)
    rw [feasSet_eq]
    exact ⟨r.2, fun x => by nlinarith [h26 x, hcon x, r.2]⟩
  obtain ⟨x0, hx0⟩ := hx0
  -- the neighbourhood
  obtain ⟨xm, -, hxm⟩ := (isCompact_univ (X := closure D)).exists_isMaxOn Set.univ_nonempty
    (Y ubar).continuous.continuousOn
  set m0 := α - Y ubar xm with hm0
  have hm0pos : 0 < m0 := by have := h26 xm; simp only [m0, Y]; linarith
  set δ0 := m0 / (2 * (‖Ainv‖ + 1)) with hδ0
  have hδ0pos : 0 < δ0 := by positivity
  have hN : ∀ u ∈ Metric.ball ubar δ0, ∀ x, Y u x < α := by
    intro u hu x
    have h1 := stateS_close Ainv f₀ φ ubar u x
    have h2 : ‖u - ubar‖ < δ0 := by rwa [Metric.mem_ball, dist_eq_norm] at hu
    have h3 : ‖Ainv‖ * ‖u - ubar‖ ≤ (‖Ainv‖ + 1) * δ0 :=
      mul_le_mul (by linarith) h2.le (norm_nonneg _) (by positivity)
    have h4 : (‖Ainv‖ + 1) * δ0 = m0 / 2 := by simp only [δ0]; field_simp
    have h5 : Y ubar x ≤ Y ubar xm := hxm (Set.mem_univ x)
    have h6 := (abs_le.1 h1).2
    simp only [Y] at h5 h6 ⊢
    simp only [m0, Y] at h4
    linarith
  have hstruct : ∀ u ∈ Metric.ball ubar δ0,
      {r : ℝ | 0 ≤ r ∧ ∀ x, Y u x + r * π x ≤ α} = Set.Icc 0 (R u) ∧
        ∃ x, 0 < π x ∧ Y u x + R u * π x = α := by
    intro u hu
    obtain ⟨R0, hR0, hS, x, hx, hact⟩ := feas_struct (Y u) π α (hN u hu) x0 hx0
    have hrad := radius_eq Ainv f₀ φ α Sigma u v R0 hR0.le hS
    have hRu : R u = R0 := by simp only [R]; rw [hrad, ENNReal.toReal_ofReal hR0.le]
    rw [hRu]
    exact ⟨hS, x, hx, hact⟩
  have S : Setup Ainv Y π α R ubar δ0 :=
    { hY := fun u k x => stateS_add Ainv f₀ φ u k x
      hδ0 := hδ0pos
      hN := hN
      hR := fun u hu => (hstruct u hu).1
      hMu := fun u hu => (hstruct u hu).2 }
  have he : ∀ u ∈ Metric.ball ubar δ0, e u = Feta m (R u) := by
    intro u hu
    simp only [e, radialProb]
    rw [feasSet_eq]
    have := (hstruct u hu).1
    simp only [Y, π, w] at this
    rw [this]
    rfl
  -- notation for the set
  set c := chiDensity m (R ubar) with hc
  have hc0 : 0 ≤ c := chiDensity_nonneg m _
  set a : closure D → L2 D := fun x => (π x)⁻¹ • ux Ainv x with ha
  have hMstar : ∀ x, x ∈ Mstar Ainv f₀ φ α Sigma ubar v ↔ Y ubar x + R ubar * π x = α := by
    intro x
    simp only [Mstar, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨S.act_pi_pos x h, h⟩
  have hinner_a : ∀ x h, inner ℝ (a x) h = (π x)⁻¹ * Ainv h x := by
    intro x h
    simp only [a, real_inner_smul_left, inner_ux]
  have hKset : Kset Ainv f₀ φ α Sigma ubar v = closure (convexHull ℝ
      (a '' Mstar Ainv f₀ φ α Sigma ubar v)) := rfl
  have hKne : (Kset Ainv f₀ φ α Sigma ubar v).Nonempty := by
    obtain ⟨x, hx, hact⟩ := S.Mne
    refine ⟨a x, ?_⟩
    rw [hKset]
    exact subset_closure (subset_convexHull ℝ _ (Set.mem_image_of_mem a ((hMstar x).2 hact)))
  show clarkeSubdiffL2 e ubar = (-c) • Kset Ainv f₀ φ α Sigma ubar v
  ext y
  constructor
  · intro hy
    have hy' : ∀ h, inner ℝ y h ≤ clarkeDir e ubar h := hy
    rcases eq_or_lt_of_le hc0 with hc0' | hcpos
    · -- `χ(ρ) = 0`
      have hy0 : y = 0 := by
        obtain ⟨s, hs⟩ := S.exists_bound y
        have h1 : clarkeDir e ubar y ≤ c * s := S.clarke_upper m e he y s hs
        rw [← hc0', zero_mul] at h1
        exact real_inner_self_nonpos.1 ((hy' y).trans h1)
      obtain ⟨z, hz⟩ := hKne
      rw [hy0, ← hc0', neg_zero]
      exact ⟨z, hz, zero_smul ℝ z⟩
    · set z := (-c)⁻¹ • y with hz
      have hyz : y = (-c) • z := by
        rw [hz, smul_smul, mul_inv_cancel₀ (by linarith : (-c) ≠ 0), one_smul]
      rw [hyz]
      refine Set.smul_mem_smul_set ?_
      by_contra hzK
      have hconv : Convex ℝ (Kset Ainv f₀ φ α Sigma ubar v) := by
        rw [hKset]; exact (convex_convexHull ℝ _).closure
      have hclosed : IsClosed (Kset Ainv f₀ φ α Sigma ubar v) := by
        rw [hKset]; exact isClosed_closure
      obtain ⟨f, u0, hfz, hfK⟩ := geometric_hahn_banach_point_closed hconv hclosed hzK
      set h := (InnerProductSpace.toDual ℝ (L2 D)).symm f with hh
      have hf : ∀ b, f b = inner ℝ b h := by
        intro b
        rw [real_inner_comm, hh, InnerProductSpace.toDual_symm_apply]
      have hs : ∀ x, Y ubar x + R ubar * π x = α → -Ainv h x ≤ (-u0) * π x := by
        intro x hact
        have hpx := S.act_pi_pos x hact
        have hmem : a x ∈ Kset Ainv f₀ φ α Sigma ubar v := by
          rw [hKset]
          exact subset_closure (subset_convexHull ℝ _ (Set.mem_image_of_mem a ((hMstar x).2 hact)))
        have h1 := hfK _ hmem
        rw [hf, hinner_a] at h1
        have h2 : u0 * π x < Ainv h x := by
          have := mul_lt_mul_of_pos_right h1 hpx
          rwa [mul_comm (π x)⁻¹, mul_assoc, inv_mul_cancel₀ hpx.ne', mul_one] at this
        linarith
      have h1 : clarkeDir e ubar h ≤ c * (-u0) := S.clarke_upper m e he h (-u0) hs
      have h2 := hy' h
      rw [hyz, real_inner_smul_left, ← hf] at h2
      have h3 : -c * f z > -c * u0 := by
        have := mul_lt_mul_of_pos_left hfz hcpos
        linarith
      linarith
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.1 hy
    intro h
    show inner ℝ ((-c) • z) h ≤ clarkeDir e ubar h
    rw [real_inner_smul_left]
    set K := clarkeDir e ubar h
    set L : L2 D →L[ℝ] ℝ := (-c) • (innerSL ℝ h) with hL
    have hL' : ∀ b, L b = -c * inner ℝ b h := by
      intro b; simp [hL, real_inner_comm]
    have hsub : Kset Ainv f₀ φ α Sigma ubar v ⊆ {b | L b ≤ K} := by
      rw [hKset]
      refine closure_minimal (convexHull_min ?_ ?_) (isClosed_le L.continuous continuous_const)
      · rintro _ ⟨x, hx, rfl⟩
        have hact := (hMstar x).1 hx
        have : -(c * (Ainv h x / π x)) ≤ K := S.clarke_lower m e he h x hact
        show L (a x) ≤ K
        rw [hL', hinner_a]
        have : -c * ((π x)⁻¹ * Ainv h x) = -(c * (Ainv h x / π x)) := by ring
        linarith
      · exact convex_halfSpace_le L.toLinearMap.isLinear K
    have := hsub hz
    simp only [Set.mem_setOf_eq, hL'] at this
    exact this

end L214


theorem solution {d m : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D) (hDne : D.Nonempty)
    (hd : d = 1 ∨ d = 2 ∨ d = 3) (hDS : IsClassS D)
    [CompactSpace (closure D)] (Ainv : L2 D →L[ℝ] C(closure D, ℝ))
    (hA : ∀ F : L2 D, ∃ y, IsDirichletSol D (⇑F) y ∧ ∀ x : closure D, Ainv F x = y x)
    (f₀ : L2 D) (φ : Fin m → L2 D) (α : ℝ)
    (hm : 0 < m) (Sigma : Matrix (Fin m) (Fin m) ℝ) (hSigma : Sigma.PosDef)
    (ubar : L2 D) (h26 : ∀ x : closure D, stateS Ainv f₀ φ ubar 0 x < α)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (hv : radius (gPDE Ainv f₀ φ α) Sigma ubar v < ⊤) :
    clarkeSubdiffL2 (fun u => radialProb (gPDE Ainv f₀ φ α) Sigma u v) ubar =
      (-(chiDensity m (radius (gPDE Ainv f₀ φ α) Sigma ubar v).toReal)) •
        Kset Ainv f₀ φ α Sigma ubar v :=
  L214.main D hDne Ainv f₀ φ α Sigma ubar h26 v hv
