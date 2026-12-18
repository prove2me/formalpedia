-- Prove2me | solution 1 for SelectiveDisclosure.footnote_10_existence_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:31:22.096382+00:00
-- url     : https://prove2.me/submissions/283fa0f8-b0e5-433c-aa46-27d05cc8d6b8

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU
import Theorems.hex_ae.hex_61.Thm_SelectiveDisclosure_continuation_fixed_point
import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg

universe u v


/-! Expectation calculus for `expect` (countably supported laws, bounded integrands). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open scoped ENNReal

variable {X Y : Type*}

/-- bounded real function -/
def Bdd (f : X → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

theorem pmf_tsum_toReal (q : PMF X) : ∑' x, (q x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top q x), q.tsum_coe, ENNReal.toReal_one]

theorem pmf_summable_toReal (q : PMF X) : Summable fun x => (q x).toReal :=
  ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)

theorem summable_mul (q : PMF X) {f : X → ℝ} (hf : Bdd f) :
    Summable fun x => (q x).toReal * f x := by
  obtain ⟨C, hC⟩ := hf
  refine Summable.of_norm_bounded ((pmf_summable_toReal q).mul_right C) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hC x) ENNReal.toReal_nonneg

theorem expect_pure (x : X) (f : X → ℝ) : expect (PMF.pure x) f = f x := by
  unfold expect
  rw [tsum_eq_single x]
  · simp
  · intro y hy; simp [PMF.pure_apply, hy]

theorem expect_const (q : PMF X) (c : ℝ) : expect q (fun _ => c) = c := by
  unfold expect
  rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

theorem expect_add (q : PMF X) {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) :
    expect q (fun x => f x + g x) = expect q f + expect q g := by
  unfold expect
  simp only [mul_add]
  exact (summable_mul q hf).tsum_add (summable_mul q hg)

theorem expect_smul (q : PMF X) (c : ℝ) (f : X → ℝ) :
    expect q (fun x => c * f x) = c * expect q f := by
  unfold expect
  rw [← tsum_mul_left]; congr 1; ext x; ring

theorem expect_mono (q : PMF X) {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g)
    (hfg : ∀ x, q x ≠ 0 → f x ≤ g x) : expect q f ≤ expect q g := by
  unfold expect
  refine (summable_mul q hf).tsum_le_tsum (fun x => ?_) (summable_mul q hg)
  by_cases hx : q x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hfg x hx) ENNReal.toReal_nonneg

theorem expect_congr (q : PMF X) {f g : X → ℝ} (hfg : ∀ x, q x ≠ 0 → f x = g x) :
    expect q f = expect q g := by
  unfold expect
  congr 1; ext x
  by_cases hx : q x = 0
  · simp [hx]
  · rw [hfg x hx]

theorem abs_expect_le (q : PMF X) {f : X → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |expect q f| ≤ C := by
  have hf : Bdd f := ⟨C, hC⟩
  have h1 : expect q f ≤ C := by
    rw [← expect_const q C]
    exact expect_mono q hf ⟨|C|, fun _ => le_abs_self _ |>.trans (by rw [abs_abs])⟩
      (fun x _ => (le_abs_self _).trans (hC x))
  have h2 : -C ≤ expect q f := by
    rw [← expect_const q (-C)]
    exact expect_mono q ⟨|C|, fun _ => by rw [abs_neg]⟩ hf
      (fun x _ => by have := hC x; rw [abs_le] at this; linarith)
  exact abs_le.2 ⟨h2, h1⟩

theorem bdd_expect {Z : Type*} (g : Z → PMF X) {f : X → ℝ} (hf : Bdd f) :
    Bdd fun z => expect (g z) f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun z => abs_expect_le (g z) hC⟩

theorem expect_bind (q : PMF X) (g : X → PMF Y) {f : Y → ℝ} (hf : Bdd f) :
    expect (q.bind g) f = expect q (fun x => expect (g x) f) := by
  obtain ⟨C, hC⟩ := hf
  unfold expect
  -- the double series
  set F : X → Y → ℝ := fun x y => (q x).toReal * ((g x y).toReal * f y) with hF
  have hsumE : ∑' p : X × Y, q p.1 * g p.1 p.2 = 1 := by
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hsumR : Summable fun p : X × Y => (q p.1 * g p.1 p.2).toReal :=
    ENNReal.summable_toReal (by rw [hsumE]; exact ENNReal.one_ne_top)
  have hsumF : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded (hsumR.mul_right C) fun p => ?_
    simp only [Function.uncurry, hF, Real.norm_eq_abs, ENNReal.toReal_mul]
    rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (hC p.2) (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)
  have hbind : ∀ y, ((q.bind g) y).toReal = ∑' x, (q x).toReal * (g x y).toReal := by
    intro y
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
    · simp only [ENNReal.toReal_mul]
    · intro x; exact ENNReal.mul_ne_top (PMF.apply_ne_top q x) (PMF.apply_ne_top (g x) y)
  calc ∑' y, ((q.bind g) y).toReal * f y = ∑' y, ∑' x, F x y := by
        congr 1; ext y; rw [hbind, ← tsum_mul_right]; congr 1; ext x; simp only [hF]; ring
    _ = ∑' x, ∑' y, F x y := hsumF.tsum_comm
    _ = ∑' x, (q x).toReal * ∑' y, (g x y).toReal * f y := by
        congr 1; ext x; simp only [hF]; rw [tsum_mul_left]

theorem expect_map (q : PMF X) (φ : X → Y) {f : Y → ℝ} (hf : Bdd f) :
    expect (q.map φ) f = expect q (f ∘ φ) := by
  rw [PMF.map, expect_bind q _ hf]
  congr 1; ext x; simp [expect_pure]

theorem expect_fintype {Z : Type*} [Fintype Z] (q : PMF Z) (f : Z → ℝ) :
    expect q f = ∑ z, (q z).toReal * f z := by
  unfold expect; rw [tsum_fintype]

end Infra

end SelectiveDisclosure


/-! CPS measure helpers and list lemmas about `disclosed`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### The CPS as a measure on the power set -/

/-- every set of plays is measurable -/
def measPlay (Θ : Type*) : MeasurableSpace (Play Θ) := ⊤

attribute [local instance] measPlay

theorem mset (s : Set (Play Θ)) : MeasurableSet s := MeasurableSpace.measurableSet_top

/-- `ν B` as a measure. -/
noncomputable def cpsM {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) : Measure (Play Θ) :=
  Measure.ofMeasurable (fun s _ => ν B s) (hν.empty B hB hne)
    (fun f _ hd => hν.iUnion B hB hne f (fun i j hij => hd hij))

theorem cpsM_apply {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (s : Set (Play Θ)) :
    cpsM hν B hB hne s = ν B s :=
  Measure.ofMeasurable_apply s (mset s)

theorem cps_union {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : Disjoint X Y) : ν B (X ∪ Y) = ν B X + ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_union hXY (mset Y)

theorem cps_mono {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : X ⊆ Y) : ν B X ≤ ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_mono hXY

theorem cps_le_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (X : Set (Play Θ)) :
    ν B X ≤ 1 := by
  rw [← hν.univ B hB hne]; exact cps_mono hν hB hne (Set.subset_univ X)

theorem cps_eq_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {C : Set (Play Θ)}
    (hBC : B ⊆ C) : ν B C = 1 :=
  le_antisymm (cps_le_one hν hB hne C) (hν.supported B hB hne ▸ cps_mono hν hB hne hBC)

theorem cps_inter {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (C : Set (Play Θ)) :
    ν B C = ν B (C ∩ B) := by
  have h1 : ν B (C ∩ Bᶜ) = 0 := by
    have h2 : ν B (B ∪ (C ∩ Bᶜ)) = ν B B + ν B (C ∩ Bᶜ) :=
      cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx)
    have h3 : ν B (B ∪ (C ∩ Bᶜ)) ≤ 1 := cps_le_one hν hB hne _
    rw [h2, hν.supported B hB hne] at h3
    have h4 : ν B (C ∩ Bᶜ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hne _)
    by_contra hc
    have : 1 < 1 + ν B (C ∩ Bᶜ) := ENNReal.lt_add_right ENNReal.one_ne_top hc
    exact absurd h3 (not_le.2 this)
  conv_lhs => rw [← Set.inter_union_compl C B]
  rw [cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2), h1, add_zero]

/-! ### Lists -/

theorem length_disclosed (hs : Hist Θ) (D : Finset ℕ) :
    (disclosed hs D).length ≤ hs.length := by
  cases hs with
  | nil => simp [disclosed]
  | cons x rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_le_add_iff_right]
    exact (List.length_filter_le _ _).trans (List.length_zipIdx).le

theorem mem_of_mem_disclosed {hs : Hist Θ} {D : Finset ℕ} {x : Experiment Θ × ℕ}
    (hx : x ∈ disclosed hs D) : x ∈ hs := by
  cases hs with
  | nil => simp [disclosed] at hx
  | cons y rest =>
    simp only [disclosed, List.mem_cons, List.mem_map, List.mem_filter] at hx
    rcases hx with hx | ⟨z, ⟨hz, _⟩, rfl⟩
    · exact hx ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hz)

theorem disclosed_eq_of_length {hs : Hist Θ} {D : Finset ℕ}
    (h : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs ∧ ∀ i ∈ Finset.Icc 1 (hs.length - 1), i ∈ D := by
  cases hs with
  | nil => simp [disclosed]
  | cons y rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at h
    have hall := List.length_filter_eq_length_iff.1 (h.trans List.length_zipIdx.symm)
    have hf := List.filter_eq_self.2 hall
    refine ⟨?_, ?_⟩
    · simp only [disclosed, hf, List.zipIdx_map_fst]
    · intro i hi
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      have hmem : (rest[j]'(by omega), 1 + j) ∈ rest.zipIdx 1 := by
        rw [List.mk_add_mem_zipIdx_iff_getElem?]; simp
      simpa using hall _ hmem

/-! ### Positivity -/

theorem pmf_toReal_pos {X : Type*} (q : PMF X) {x : X} (hx : q x ≠ 0) : 0 < (q x).toReal :=
  ENNReal.toReal_pos hx (PMF.apply_ne_top q x)

theorem naiveLik_pos (E : Environment Θ A) (h : Hist Θ) (θ : Θ)
    (hh : ∀ x ∈ h, x.1 θ x.2 ≠ 0) : 0 < naiveLik E h θ := by
  unfold naiveLik Environment.π0
  refine mul_pos (pmf_toReal_pos _ (E.prior_pos θ)) (List.prod_pos ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  exact pmf_toReal_pos _ (hh x hx)

theorem naiveLik_nonneg (E : Environment Θ A) (h : Hist Θ) (θ : Θ) : 0 ≤ naiveLik E h θ := by
  unfold naiveLik
  refine mul_nonneg ENNReal.toReal_nonneg (List.prod_nonneg ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact ENNReal.toReal_nonneg


end Infra

end SelectiveDisclosure


/-! The play law of a sender strategy, and the identification of `ν(· | Ω)` with it. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### Support of `addRun` -/

theorem prefix_append_unique {l hs : Hist Θ} {a b : Experiment Θ × ℕ}
    (ha : l ++ [a] <+: hs) (hb : l ++ [b] <+: hs) : a = b := by
  have h2 : l ++ [a] = l ++ [b] := by
    have hl : (l ++ [a]).length = (l ++ [b]).length := by simp
    rcases List.prefix_of_prefix_length_le ha hb hl.le with h
    exact h.eq_of_length hl
  simpa using h2

theorem addRun_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (m : ℕ) (h hs : Hist Θ), σs.addRun θ t m h hs ≠ 0 →
      h <+: hs ∧ hs.length ≤ h.length + m ∧
        ((∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ x ∈ hs, x.1 θ x.2 ≠ 0) := by
  intro m
  induction m with
  | zero =>
    intro h hs hne
    simp only [SenderStrategy.addRun, PMF.pure_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hne
    subst hne
    exact ⟨List.prefix_refl _, by simp, fun h x hx => h x hx⟩
  | succ m ih =>
    intro h hs hne
    simp only [SenderStrategy.addRun] at hne
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hne
    obtain ⟨o, ho, hs'⟩ := hne
    cases o with
    | none =>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hs'
      subst hs'
      exact ⟨List.prefix_refl _, by simp, fun h x hx => h x hx⟩
    | some σ =>
      simp only [PMF.mem_support_bind_iff] at hs'
      obtain ⟨s, hs1, hs2⟩ := hs'
      obtain ⟨h1, h2, h3⟩ := ih _ _ ((PMF.mem_support_iff _ _).1 hs2)
      refine ⟨(List.prefix_append h [(σ, s)]).trans h1, by simp at h2; omega, fun hh => h3 ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hh x hx
      · exact (PMF.mem_support_iff _ _).1 hs1

theorem addRun_self (σs : SenderStrategy Θ) (θ : Θ) (t m : ℕ) (h : Hist Θ) :
    σs.addRun θ t (m + 1) h h = σs.next t h none := by
  simp only [SenderStrategy.addRun]
  rw [PMF.bind_apply, tsum_eq_single none]
  · simp
  · intro o ho
    cases o with
    | none => exact absurd rfl ho
    | some σ =>
      simp only
      rw [PMF.bind_apply]
      have : ∀ s, σs.addRun θ t m (h ++ [(σ, s)]) h = 0 := by
        intro s
        by_contra hc
        have := (addRun_support σs θ t m _ _ hc).1.length_le
        simp at this
      simp [this]

theorem addRun_step (σs : SenderStrategy Θ) (θ : Θ) (t m : ℕ) (h hs : Hist Θ)
    (x : Experiment Θ × ℕ) (hx : h ++ [x] <+: hs) :
    σs.addRun θ t (m + 1) h hs =
      σs.next t h (some x.1) * x.1 θ x.2 * σs.addRun θ t m (h ++ [x]) hs := by
  simp only [SenderStrategy.addRun]
  rw [PMF.bind_apply, tsum_eq_single (some x.1)]
  · simp only
    rw [PMF.bind_apply, tsum_eq_single x.2]
    · rw [mul_assoc]
    · intro s hs'
      have : σs.addRun θ t m (h ++ [(x.1, s)]) hs = 0 := by
        by_contra hc
        have := prefix_append_unique (addRun_support σs θ t m _ _ hc).1 hx
        exact hs' (by rw [← this])
      rw [this, mul_zero]
  · intro o ho
    cases o with
    | none =>
      simp only [PMF.pure_apply]
      have : hs ≠ h := by
        intro he; have := hx.length_le; rw [he] at this; simp at this
      simp [this]
    | some σ =>
      simp only
      rw [PMF.bind_apply]
      have : ∀ s, σs.addRun θ t m (h ++ [(σ, s)]) hs = 0 := by
        intro s
        by_contra hc
        have := prefix_append_unique (addRun_support σs θ t m _ _ hc).1 hx
        exact ho (by rw [← this])
      simp [this]

/-! ### Node sets -/

theorem nodeSet_eq_discSet' (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length = t + 1) :
    nodeSet p θ t h = discSet p θ t h := by
  ext P
  constructor
  · rintro ⟨hF, hθ, ht, hpre⟩
    refine ⟨hF, hθ, ht, (hpre.eq_of_length_le ?_).symm⟩
    have := hF.2.2.1; rw [ht] at this; omega
  · rintro ⟨hF, hθ, ht, hhs⟩
    exact ⟨hF, hθ, ht, hhs ▸ List.prefix_refl _⟩

theorem leafSet_eq_singleton {p : PMF ℕ} {P : Play Θ} (hP : Feasible p P) :
    leafSet p P.θ P.t P.hs P.D = {P} := by
  ext Q
  simp only [leafSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩
    cases P; cases Q; simp_all
  · rintro rfl; exact ⟨hP, rfl, rfl, rfl, rfl⟩

theorem prefix_take_succ {h hs : Hist Θ} (hpre : h <+: hs) (hlt : h.length < hs.length) :
    h ++ [hs[h.length]] <+: hs := by
  have h1 : h = hs.take h.length := (List.prefix_iff_eq_take.1 hpre)
  have h2 : hs.take (h.length + 1) = hs.take h.length ++ [hs[h.length]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
  rw [← h1] at h2
  rw [← h2]
  exact List.take_prefix _ _

variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}

theorem node_singleton (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (θ : Θ) (t : ℕ) :
    ∀ (m : ℕ) (h : Hist Θ), h ≠ [] → h.length + m = t + 1 → ∀ P ∈ nodeSet p θ t h,
      ν (nodeSet p θ t h) {P} = σs.addRun θ t m h P.hs * σs.disclose t P.hs P.D := by
  intro m
  induction m with
  | zero =>
    intro h hne hlen P hP
    have hPhs : P.hs = h := by
      obtain ⟨hF, hθ, ht, hpre⟩ := hP
      refine (hpre.eq_of_length_le ?_).symm
      have := hF.2.2.1; rw [ht] at this; omega
    rw [nodeSet_eq_discSet' p θ t h (by omega)] at hP ⊢
    have hl : leafSet p θ t h P.D = {P} := by
      have := leafSet_eq_singleton hP.1; rwa [hP.2.1, hP.2.2.1, hPhs] at this
    rw [← hl, hind.disc θ t h P.D ⟨P, hP⟩, hPhs]
    simp [SenderStrategy.addRun]
  | succ m ih =>
    intro h hne hlen P hP
    obtain ⟨hF, hθ, ht, hpre⟩ := hP
    have hPmem : P ∈ nodeSet p θ t h := ⟨hF, hθ, ht, hpre⟩
    have hsub : nodeSet p θ t h ⊆ feasibleSet p := fun Q hQ => hQ.1
    by_cases hPh : P.hs = h
    · have hPd : P ∈ discSet p θ t h := ⟨hF, hθ, ht, hPh⟩
      have hds : discSet p θ t h ⊆ nodeSet p θ t h :=
        fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2 ▸ List.prefix_refl _⟩
      have hc := hν.chain {P} (discSet p θ t h) (nodeSet p θ t h)
        (Set.singleton_subset_iff.2 hPd) hds hsub ⟨P, hPd⟩
      have hl : leafSet p θ t h P.D = {P} := by
        have := leafSet_eq_singleton hF; rwa [hθ, ht, hPh] at this
      rw [← hc, ← hl, hind.disc θ t h P.D ⟨P, hPd⟩,
        hind.stop θ t h hne (by omega) ⟨P, hPmem⟩, hPh, addRun_self, mul_comm]
    · have hlt : h.length < P.hs.length := by
        rcases Nat.lt_or_ge h.length P.hs.length with h1 | h1
        · exact h1
        · exact absurd (hpre.eq_of_length_le h1).symm hPh
      set x := P.hs[h.length] with hx
      have hpx := prefix_take_succ hpre hlt
      have hPx : P ∈ nodeSet p θ t (h ++ [x]) := ⟨hF, hθ, ht, hpx⟩
      have hns : nodeSet p θ t (h ++ [x]) ⊆ nodeSet p θ t h :=
        fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h [x]).trans hQ.2.2.2⟩
      have hc := hν.chain {P} (nodeSet p θ t (h ++ [x])) (nodeSet p θ t h)
        (Set.singleton_subset_iff.2 hPx) hns hsub ⟨P, hPx⟩
      have hexp := hind.exp θ t h x.1 x.2 hne (by omega) ⟨P, hPmem⟩
      rw [← hc, ih (h ++ [x]) (by simp) (by simp; omega) P hPx, hexp,
        addRun_step σs θ t m h P.hs x hpx]
      ring

/-! ### The play law -/

/-- The law of the whole play `(θ, t, hs, D)` under the strategy `σs`. -/
noncomputable def playLaw (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) :
    PMF (Play Θ) :=
  E.prior.bind fun θ => p.bind fun t => (σs.fullHistLaw θ t).bind fun hs =>
    (σs.disclose t hs).map fun D => (⟨θ, t, hs, D⟩ : Play Θ)

theorem bind_apply_key {α β : Type*} (q : PMF α) (f : α → PMF β) (key : β → α)
    (hkey : ∀ a, ∀ b ∈ (f a).support, key b = a) (b : β) :
    (q.bind f) b = q (key b) * f (key b) b := by
  rw [PMF.bind_apply, tsum_eq_single (key b)]
  intro a ha
  have : f a b = 0 := by
    by_contra hc
    exact ha (hkey a b ((PMF.mem_support_iff _ _).2 hc)).symm
  rw [this, mul_zero]

theorem fullHistLaw_cons (θ : Θ) (t : ℕ) (x0 : Experiment Θ × ℕ) (rest : Hist Θ) :
    σs.fullHistLaw θ t (x0 :: rest) =
      σs.init x0.1 * x0.1 θ x0.2 * σs.addRun θ t t [x0] (x0 :: rest) := by
  unfold SenderStrategy.fullHistLaw
  rw [PMF.bind_apply, tsum_eq_single x0.1]
  · rw [PMF.bind_apply, tsum_eq_single x0.2, mul_assoc]
    intro s hs
    have : σs.addRun θ t t [(x0.1, s)] (x0 :: rest) = 0 := by
      by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at this
      exact hs (by rw [← this])
    rw [this, mul_zero]
  · intro σ hσ
    rw [PMF.bind_apply]
    have : ∀ s, σs.addRun θ t t [(σ, s)] (x0 :: rest) = 0 := by
      intro s
      by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at this
      exact hσ (by rw [← this])
    simp [this]

theorem fullHistLaw_nil (θ : Θ) (t : ℕ) : σs.fullHistLaw θ t [] = 0 := by
  unfold SenderStrategy.fullHistLaw
  rw [PMF.bind_apply]
  have : ∀ σ₀ : Experiment Θ, (σ₀ θ).bind (fun s₀ => σs.addRun θ t t [(σ₀, s₀)]) [] = 0 := by
    intro σ₀
    rw [PMF.bind_apply]
    have : ∀ s, σs.addRun θ t t [(σ₀, s)] [] = 0 := by
      intro s; by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1.length_le
      simp at this
    simp [this]
  simp [this]

theorem playLaw_apply (P : Play Θ) :
    playLaw E p σs P =
      E.prior P.θ * p P.t * σs.fullHistLaw P.θ P.t P.hs * σs.disclose P.t P.hs P.D := by
  unfold playLaw
  rw [bind_apply_key _ _ (fun Q => Q.θ)]
  · rw [bind_apply_key _ _ (fun Q => Q.t)]
    · rw [bind_apply_key _ _ (fun Q => Q.hs)]
      · rw [PMF.map_apply, tsum_eq_single P.D]
        · simp only [ite_true]; ring
        · intro D hD; simp only [ite_eq_right_iff]; intro hP; exact absurd (by rw [hP]) hD
      · intro hs Q hQ
        simp only [PMF.support_map, Set.mem_image] at hQ
        obtain ⟨D, _, rfl⟩ := hQ; rfl
    · intro t Q hQ
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hQ
      obtain ⟨hs, _, D, _, rfl⟩ := hQ; rfl
  · intro θ Q hQ
    simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hQ
    obtain ⟨t, _, hs, _, D, _, rfl⟩ := hQ; rfl

attribute [local instance] measPlay

theorem root_singleton (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {P : Play Θ}
    (hP : Feasible p P) : ν (feasibleSet p) {P} = playLaw E p σs P := by
  obtain ⟨θ, t, hs, D⟩ := P
  obtain ⟨hpt, hne, hlen, hpos, hD⟩ := hP
  simp only at hpt hne hlen hpos hD
  obtain ⟨x0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hPf : Feasible p (⟨θ, t, x0 :: rest, D⟩ : Play Θ) := ⟨hpt, hne, hlen, hpos, hD⟩
  have hP1 : (⟨θ, t, x0 :: rest, D⟩ : Play Θ) ∈ nodeSet p θ t [x0] :=
    ⟨hPf, rfl, rfl, by simp⟩
  have hP0 : (⟨θ, t, x0 :: rest, D⟩ : Play Θ) ∈ nodeSet p θ t [] :=
    ⟨hPf, rfl, rfl, List.nil_prefix⟩
  have hs10 : nodeSet p θ t [x0] ⊆ nodeSet p θ t [] :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, List.nil_prefix⟩
  have hs0 : nodeSet p θ t [] ⊆ feasibleSet p := fun Q hQ => hQ.1
  have c1 := hν.chain {(⟨θ, t, x0 :: rest, D⟩ : Play Θ)} (nodeSet p θ t [x0]) (nodeSet p θ t [])
    (Set.singleton_subset_iff.2 hP1) hs10 hs0 ⟨_, hP1⟩
  have c2 := hν.chain {(⟨θ, t, x0 :: rest, D⟩ : Play Θ)} (nodeSet p θ t []) (feasibleSet p)
    (Set.singleton_subset_iff.2 hP0) hs0 subset_rfl ⟨_, hP0⟩
  have hn := node_singleton hν hind θ t t [x0] (by simp) (by simp; omega) _ hP1
  have hi := hind.init θ t x0.1 x0.2 ⟨_, hP0⟩
  rw [show ((x0.1, x0.2) : Experiment Θ × ℕ) = x0 from rfl] at hi
  rw [← c2, ← c1, hn, hi, hind.root, playLaw_apply, fullHistLaw_cons]
  simp only
  ring

theorem playLaw_feasible (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {P : Play Θ}
    (hP : playLaw E p σs P ≠ 0) : Feasible p P := by
  rw [playLaw_apply] at hP
  have h1 : E.prior P.θ * p P.t * σs.fullHistLaw P.θ P.t P.hs ≠ 0 := left_ne_zero_of_mul hP
  have hdisc : σs.disclose P.t P.hs P.D ≠ 0 := right_ne_zero_of_mul hP
  have hfh : σs.fullHistLaw P.θ P.t P.hs ≠ 0 := right_ne_zero_of_mul h1
  have hpt : p P.t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
  obtain ⟨θ, t, hs, D⟩ := P
  simp only at hdisc hfh hpt ⊢
  cases hs with
  | nil => exact absurd (fullHistLaw_nil θ t) hfh
  | cons x0 rest =>
    rw [fullHistLaw_cons] at hfh
    have hx0 : x0.1 θ x0.2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hfh)
    obtain ⟨_, hlen, hpos⟩ := addRun_support σs θ t t _ _ (right_ne_zero_of_mul hfh)
    have hpos' := hpos (by simp [hx0])
    simp only [List.length_cons, List.length_nil] at hlen
    have hfe : Feasible p (⟨θ, t, x0 :: rest, ∅⟩ : Play Θ) :=
      ⟨hpt, by simp, by simp; omega, hpos', by simp⟩
    refine ⟨hpt, by simp, by simp; omega, hpos', ?_⟩
    by_contra hD
    have hdn : (discSet p θ t (x0 :: rest)).Nonempty := ⟨_, hfe, rfl, rfl, rfl⟩
    have hle : leafSet p θ t (x0 :: rest) D = ∅ := by
      ext Q; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hQ, -, -, h3, h4⟩
      exact hD (h3 ▸ h4 ▸ hQ.2.2.2.2)
    have := hind.disc θ t (x0 :: rest) D hdn
    rw [hle, hν.empty _ (fun Q hQ => hQ.1) hdn] at this
    exact hdisc this.symm

theorem feasible_nonempty (E : Environment Θ A) (p : PMF ℕ) :
    (feasibleSet p : Set (Play Θ)).Nonempty := by
  obtain ⟨t, ht⟩ : ∃ t, p t ≠ 0 := by
    obtain ⟨t, ht⟩ := p.support_nonempty; exact ⟨t, (PMF.mem_support_iff _ _).1 ht⟩
  obtain ⟨θ, -⟩ := E.prior.support_nonempty
  exact ⟨⟨θ, t, [(fun _ => PMF.pure 0, 0)], ∅⟩, ht, by simp, by simp, by simp, by simp⟩

theorem nu_root_apply (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (S : Set (Play Θ)) :
    ν (feasibleSet p) S = (playLaw E p σs).toOuterMeasure S := by
  have hΩ := feasible_nonempty E p
  set μ := cpsM hν (feasibleSet p) subset_rfl hΩ with hμ
  set T := (playLaw E p σs).support with hT
  have hTc : T.Countable := PMF.support_countable _
  have hST : ∀ S : Set (Play Θ), μ (S ∩ T) = (playLaw E p σs).toOuterMeasure (S ∩ T) := by
    intro S
    conv_lhs => rw [← Set.biUnion_of_singleton (S ∩ T)]
    rw [measure_biUnion (hTc.mono Set.inter_subset_right)
      (fun x _ y _ hxy => Set.disjoint_singleton.2 hxy) (fun _ _ => mset _)]
    rw [PMF.toOuterMeasure_apply, ← tsum_subtype (S ∩ T) (playLaw E p σs)]
    congr 1; ext x
    rw [hμ, cpsM_apply]
    exact root_singleton hν hind (playLaw_feasible hν hind ((PMF.mem_support_iff _ _).1 x.2.2))
  have hT1 : μ T = 1 := by
    have := hST Set.univ
    rw [Set.univ_inter] at this
    rw [this, PMF.toOuterMeasure_apply_eq_one_iff]
  have huniv : μ Set.univ = 1 := by rw [hμ, cpsM_apply, hν.univ _ subset_rfl hΩ]
  have hTc0 : μ Tᶜ = 0 := by
    rw [measure_compl (mset T) (by rw [hT1]; exact ENNReal.one_ne_top), huniv, hT1, tsub_self]
  rw [← cpsM_apply hν subset_rfl hΩ S, ← hμ, ← measure_inter_add_diff S (mset T), hST,
    PMF.toOuterMeasure_apply_inter_support]
  have : μ (S \ T) = 0 := measure_mono_null (fun x hx => hx.2) hTc0
  rw [this, add_zero]

theorem recvLaw_eq (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    σs.recvLaw θ t = (σs.fullHistLaw θ t).bind (σs.contDisc t) := by
  unfold SenderStrategy.recvLaw SenderStrategy.fullHistLaw SenderStrategy.contExp
  simp only [PMF.bind_bind, List.length_singleton, Nat.add_sub_cancel]

theorem playLaw_map (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) :
    (playLaw E p σs).map (fun P => (P.θ, disclosed P.hs P.D)) =
      E.prior.bind (fun θ => (p.bind fun t => σs.recvLaw θ t).map fun h => (θ, h)) := by
  unfold playLaw
  simp only [PMF.map_bind, PMF.map_comp, recvLaw_eq, SenderStrategy.contDisc]
  rfl

theorem nu_recv_theta (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) (θ : Θ) :
    ν (feasibleSet p) (recvInfo p h ∩ {P | P.θ = θ}) =
      E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  rw [nu_root_apply hν hind, ← PMF.toOuterMeasure_apply_inter_support]
  have hset : (recvInfo p h ∩ {P | P.θ = θ}) ∩ (playLaw E p σs).support =
      ((fun P : Play Θ => (P.θ, disclosed P.hs P.D)) ⁻¹' {(θ, h)}) ∩ (playLaw E p σs).support := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩
      exact ⟨⟨⟨playLaw_feasible hν hind ((PMF.mem_support_iff _ _).1 h3), h1⟩, h2⟩, h3⟩
  rw [hset, PMF.toOuterMeasure_apply_inter_support, ← PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_singleton, playLaw_map,
    bind_apply_key _ _ Prod.fst]
  · simp only
    rw [PMF.map_apply, tsum_eq_single h]
    · simp [PMF.bind_apply]
    · intro b hb
      split_ifs with he
      · exact absurd (congrArg Prod.snd he) (Ne.symm hb)
      · rfl
  · intro θ' x hx
    simp only [PMF.support_map, Set.mem_image] at hx
    obtain ⟨_, _, rfl⟩ := hx; rfl

/-- On-path Bayes rule in `ℝ≥0∞`. -/
theorem recv_bayes (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ)
    (hR : (recvInfo p h).Nonempty) (θ : Θ) :
    ν (recvInfo p h) {P | P.θ = θ} * ν (feasibleSet p) (recvInfo p h) =
      E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  rw [← nu_recv_theta hν hind h θ, cps_inter hν hRs hR,
    hν.chain _ (recvInfo p h) (feasibleSet p) Set.inter_subset_right hRs subset_rfl hR,
    Set.inter_comm]

/-- Total mass of the receiver's information set. -/
theorem nu_recv (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) :
    ν (feasibleSet p) (recvInfo p h) = ∑ θ, E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  have hΩ := feasible_nonempty E p
  simp only [← nu_recv_theta hν hind h]
  rw [← cpsM_apply hν subset_rfl hΩ]
  simp only [← cpsM_apply hν subset_rfl hΩ]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
    fun P h1 h2 => hij (h1.2.symm.trans h2.2)) (fun _ _ => mset _)]
  congr 1
  ext P; simp

end Infra

end SelectiveDisclosure


/-! The CPS conditioned on any sender node is the law of the strategy's continuation. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the law of the play continuing from the node `(θ, t, h)` -/
noncomputable def nodeLaw (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) : PMF (Play Θ) :=
  (σs.addRun θ t (t + 1 - h.length) h).bind fun hs =>
    (σs.disclose t hs).map fun D => (⟨θ, t, hs, D⟩ : Play Θ)

theorem nodeLaw_apply (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (P : Play Θ)
    (hθ : P.θ = θ) (ht : P.t = t) :
    nodeLaw σs θ t h P = σs.addRun θ t (t + 1 - h.length) h P.hs * σs.disclose t P.hs P.D := by
  unfold nodeLaw
  rw [bind_apply_key _ _ (fun Q => Q.hs)]
  · rw [PMF.map_apply, tsum_eq_single P.D]
    · obtain ⟨θ', t', hs, D⟩ := P
      simp only at hθ ht ⊢
      subst hθ ht
      simp
    · intro D hD
      rw [if_neg]
      intro hP; apply hD; rw [hP]
  · intro hs Q hQ
    simp only [PMF.support_map, Set.mem_image] at hQ
    obtain ⟨D, _, rfl⟩ := hQ; rfl

theorem nodeLaw_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) {P : Play Θ}
    (hP : nodeLaw σs θ t h P ≠ 0) :
    P.θ = θ ∧ P.t = t ∧ σs.addRun θ t (t + 1 - h.length) h P.hs ≠ 0 ∧
      σs.disclose t P.hs P.D ≠ 0 := by
  unfold nodeLaw at hP
  rw [← PMF.mem_support_iff] at hP
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hP
  obtain ⟨hs, hhs, D, hD, rfl⟩ := hP
  exact ⟨rfl, rfl, (PMF.mem_support_iff _ _).1 hhs, (PMF.mem_support_iff _ _).1 hD⟩

variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}

theorem nodeLaw_mem (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {θ : Θ} {t : ℕ} {h : Hist Θ}
    (hne : h ≠ []) (hlen : h.length ≤ t + 1) (hN : (nodeSet p θ t h).Nonempty) {P : Play Θ}
    (hP : nodeLaw σs θ t h P ≠ 0) : P ∈ nodeSet p θ t h := by
  obtain ⟨hθ, ht, hadd, hdisc⟩ := nodeLaw_support σs θ t h hP
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hhpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)
  obtain ⟨hpre, hl, hpos⟩ := addRun_support σs θ t _ _ _ hadd
  have hpos' := hpos hhpos
  obtain ⟨θ', t', hs, D⟩ := P
  simp only at hθ ht hdisc hpre hl hpos'
  subst hθ ht
  have hsne : hs ≠ [] := fun h0 => hne (List.prefix_nil.1 (h0 ▸ hpre))
  have hlen' : hs.length ≤ t' + 1 := by omega
  have hfe : Feasible p (⟨θ', t', hs, ∅⟩ : Play Θ) := ⟨hpt, hsne, hlen', hpos', by simp⟩
  have hF : Feasible p (⟨θ', t', hs, D⟩ : Play Θ) := by
    refine ⟨hpt, hsne, hlen', hpos', ?_⟩
    by_contra hD
    have hdn : (discSet p θ' t' hs).Nonempty := ⟨_, hfe, rfl, rfl, rfl⟩
    have hle : leafSet p θ' t' hs D = ∅ := by
      ext Q; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hQ, -, -, h3, h4⟩
      exact hD (h3 ▸ h4 ▸ hQ.2.2.2.2)
    have := hind.disc θ' t' hs D hdn
    rw [hle, hν.empty _ (fun Q hQ => hQ.1) hdn] at this
    exact hdisc this.symm
  exact ⟨hF, rfl, rfl, hpre⟩

attribute [local instance] measPlay

/-- **The CPS at a node is the continuation law.** -/
theorem nu_node_apply (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {θ : Θ} {t : ℕ}
    {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1) (hN : (nodeSet p θ t h).Nonempty)
    (S : Set (Play Θ)) :
    ν (nodeSet p θ t h) S = (nodeLaw σs θ t h).toOuterMeasure S := by
  have hsub : nodeSet p θ t h ⊆ feasibleSet p := fun Q hQ => hQ.1
  set μ := cpsM hν (nodeSet p θ t h) hsub hN with hμ
  set T := (nodeLaw σs θ t h).support with hT
  have hTc : T.Countable := PMF.support_countable _
  have hST : ∀ S : Set (Play Θ), μ (S ∩ T) = (nodeLaw σs θ t h).toOuterMeasure (S ∩ T) := by
    intro S
    conv_lhs => rw [← Set.biUnion_of_singleton (S ∩ T)]
    rw [measure_biUnion (hTc.mono Set.inter_subset_right)
      (fun x _ y _ hxy => Set.disjoint_singleton.2 hxy) (fun _ _ => mset _)]
    rw [PMF.toOuterMeasure_apply, ← tsum_subtype (S ∩ T) (nodeLaw σs θ t h)]
    congr 1; ext x
    rw [hμ, cpsM_apply]
    have hx := (PMF.mem_support_iff _ _).1 x.2.2
    have hmem := nodeLaw_mem hν hind hne hlen hN hx
    obtain ⟨hθ, ht, -, -⟩ := nodeLaw_support σs θ t h hx
    rw [node_singleton hν hind θ t (t + 1 - h.length) h hne (by omega) _ hmem,
      nodeLaw_apply σs θ t h _ hθ ht]
  have hT1 : μ T = 1 := by
    have := hST Set.univ
    rw [Set.univ_inter] at this
    rw [this, PMF.toOuterMeasure_apply_eq_one_iff]
  have huniv : μ Set.univ = 1 := by rw [hμ, cpsM_apply, hν.univ _ hsub hN]
  have hTc0 : μ Tᶜ = 0 := by
    rw [measure_compl (mset T) (by rw [hT1]; exact ENNReal.one_ne_top), huniv, hT1, tsub_self]
  rw [← cpsM_apply hν hsub hN S, ← hμ, ← measure_inter_add_diff S (mset T), hST,
    PMF.toOuterMeasure_apply_inter_support]
  have : μ (S \ T) = 0 := measure_mono_null (fun x hx => hx.2) hTc0
  rw [this, add_zero]

theorem contExp_eq_map (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    σs.contExp θ t h = (nodeLaw σs θ t h).map fun P => disclosed P.hs P.D := by
  unfold SenderStrategy.contExp SenderStrategy.contDisc nodeLaw
  rw [PMF.map_bind]
  congr 1; funext hs
  rw [PMF.map_comp]
  rfl

/-- **Receiver information sets seen from a node**: `ν(R(h') | (θ, t, h))` is the probability that
the continuation from `(θ, t, h)` discloses `h'`. -/
theorem nu_node_recv (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {θ : Θ} {t : ℕ}
    {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1) (hN : (nodeSet p θ t h).Nonempty)
    (h' : Hist Θ) :
    ν (nodeSet p θ t h) (recvInfo p h') = σs.contExp θ t h h' := by
  rw [nu_node_apply hν hind hne hlen hN, contExp_eq_map, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_inter_support,
    ← PMF.toOuterMeasure_apply_inter_support (s := (fun P : Play Θ => disclosed P.hs P.D) ⁻¹' {h'})]
  congr 1
  ext P
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, recvInfo,
    Set.mem_setOf_eq, PMF.mem_support_iff]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨(nodeLaw_mem hν hind hne hlen hN h2).1, h1⟩, h2⟩

end Infra

end SelectiveDisclosure


/-! A lexicographic construction of all-set conditional probability systems: the feasible plays are
split into classes indexed by a well-ordered key; every class carries a finite, positive weight; and
`ν(· | B)` is the normalized weight on the first class that meets `B`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ : Type*} {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- the data of a lexicographic CPS -/
structure LexData (Θ : Type*) (K : Type*) (p : PMF ℕ) where
  /-- the class of a play -/
  κ : Play Θ → K
  /-- the weight of a play within its class -/
  w : Play Θ → ENNReal
  pos : ∀ P ∈ feasibleSet p, w P ≠ 0
  fin : ∀ k, ∑' P, ({P | P ∈ feasibleSet p ∧ κ P = k}).indicator w P ≠ ⊤

variable {p : PMF ℕ} (L : LexData Θ K p)

/-- total weight of a set -/
noncomputable def LexData.S (X : Set (Play Θ)) : ENNReal := ∑' P, X.indicator L.w P

/-- the first class meeting `B` -/
noncomputable def LexData.key (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) : K :=
  wellFounded_lt.min (L.κ '' (B ∩ feasibleSet p)) (hB.image _)

/-- the plays of class `k` -/
def LexData.cls (k : K) : Set (Play Θ) := {P | P ∈ feasibleSet p ∧ L.κ P = k}

open Classical in
/-- the lexicographic conditional law -/
noncomputable def LexData.nu : ConditionalLaw (Play Θ) := fun B C =>
  if hB : (B ∩ feasibleSet p).Nonempty then
    L.S (B ∩ C ∩ L.cls (L.key B hB)) / L.S (B ∩ L.cls (L.key B hB))
  else 0

theorem LexData.S_mono {X Y : Set (Play Θ)} (h : X ⊆ Y) : L.S X ≤ L.S Y :=
  ENNReal.tsum_le_tsum fun P => Set.indicator_le_indicator_of_subset h (fun _ => by simp) P

theorem LexData.S_empty_of {X : Set (Play Θ)} (h : X = ∅) : L.S X = 0 := by
  subst h; simp [LexData.S]

theorem LexData.key_mem (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    ∃ P ∈ B ∩ feasibleSet p, L.κ P = L.key B hB :=
  wellFounded_lt.min_mem (L.κ '' (B ∩ feasibleSet p)) (hB.image _)

theorem LexData.key_le (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) {P : Play Θ}
    (hP : P ∈ B ∩ feasibleSet p) : L.key B hB ≤ L.κ P :=
  not_lt.1 (wellFounded_lt.not_lt_min (L.κ '' (B ∩ feasibleSet p)) (x := L.κ P) ⟨P, hP, rfl⟩)

theorem LexData.key_eq (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) (k : K)
    (hk : ∃ P ∈ B ∩ feasibleSet p, L.κ P = k) (hmin : ∀ P ∈ B ∩ feasibleSet p, k ≤ L.κ P) :
    L.key B hB = k := by
  obtain ⟨P, hP, rfl⟩ := hk
  obtain ⟨Q, hQ, hQk⟩ := L.key_mem B hB
  exact le_antisymm (L.key_le B hB hP) (hQk ▸ hmin Q hQ)

theorem LexData.S_cls_pos (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    L.S (B ∩ L.cls (L.key B hB)) ≠ 0 := by
  obtain ⟨P, hP, hPk⟩ := L.key_mem B hB
  have hmem : P ∈ B ∩ L.cls (L.key B hB) := ⟨hP.1, hP.2, hPk⟩
  have := ENNReal.le_tsum (f := fun Q => (B ∩ L.cls (L.key B hB)).indicator L.w Q) P
  rw [Set.indicator_of_mem hmem] at this
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (L.pos P hP.2)) this)

theorem LexData.S_cls_ne_top (X : Set (Play Θ)) (k : K) : L.S (X ∩ L.cls k) ≠ ⊤ :=
  ne_top_of_le_ne_top (L.fin k) (L.S_mono Set.inter_subset_right)

theorem LexData.nu_eq (B C : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    L.nu B C = L.S (B ∩ C ∩ L.cls (L.key B hB)) / L.S (B ∩ L.cls (L.key B hB)) := by
  unfold LexData.nu; rw [dif_pos hB]

theorem LexData.isCPS : IsCPS p L.nu where
  empty := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B ∅ hB', L.S_empty_of (by simp), ENNReal.zero_div]
  univ := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B _ hB', Set.inter_univ]
    exact ENNReal.div_self (L.S_cls_pos B hB') (L.S_cls_ne_top B _)
  iUnion := fun B hBF hB C hC => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    simp only [L.nu_eq B _ hB']
    set G := L.cls (L.key B hB')
    have hpt : ∀ P, (B ∩ (⋃ i, C i) ∩ G).indicator L.w P =
        ∑' i, (B ∩ C i ∩ G).indicator L.w P := by
      intro P
      by_cases hP : P ∈ B ∩ (⋃ i, C i) ∩ G
      · obtain ⟨⟨hPB, hPC⟩, hPG⟩ := hP
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hPC
        rw [Set.indicator_of_mem (show P ∈ B ∩ (⋃ i, C i) ∩ G from ⟨⟨hPB, hPC⟩, hPG⟩), tsum_eq_single j]
        · rw [Set.indicator_of_mem (show P ∈ B ∩ C j ∩ G from ⟨⟨hPB, hj⟩, hPG⟩)]
        · intro i hi
          rw [Set.indicator_of_notMem]
          rintro ⟨⟨-, hi'⟩, -⟩
          exact Set.disjoint_left.1 (hC i j hi) hi' hj
      · rw [Set.indicator_of_notMem hP]
        symm
        refine ENNReal.tsum_eq_zero.2 fun i => Set.indicator_of_notMem ?_ _
        rintro ⟨⟨hPB, hPC⟩, hPG⟩
        exact hP ⟨⟨hPB, Set.mem_iUnion.2 ⟨i, hPC⟩⟩, hPG⟩
    unfold LexData.S
    simp only [hpt]
    rw [ENNReal.tsum_comm, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    simp only [div_eq_mul_inv]
  supported := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B _ hB', Set.inter_self]
    exact ENNReal.div_self (L.S_cls_pos B hB') (L.S_cls_ne_top B _)
  chain := fun C B A' hCB hBA hAF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by
      rwa [Set.inter_eq_left.2 (hBA.trans hAF)]
    have hA' : (A' ∩ feasibleSet p).Nonempty := hB'.mono (Set.inter_subset_inter_left _ hBA)
    rw [L.nu_eq B C hB', L.nu_eq A' B hA', L.nu_eq A' C hA']
    have hle : L.key A' hA' ≤ L.key B hB' := by
      obtain ⟨P, hP, hPk⟩ := L.key_mem B hB'
      rw [← hPk]
      exact L.key_le A' hA' ⟨hBA hP.1, hP.2⟩
    rcases hle.lt_or_eq with hlt | heq
    · have h0 : A' ∩ B ∩ L.cls (L.key A' hA') = ∅ := by
        ext P
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hAB hPc
        have := L.key_le B hB' ⟨hAB.2, hPc.1⟩
        rw [hPc.2] at this
        exact absurd hlt (not_lt.2 this)
      have h0' : A' ∩ C ∩ L.cls (L.key A' hA') = ∅ := by
        ext P
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hAC hPc
        have : P ∈ A' ∩ B ∩ L.cls (L.key A' hA') := ⟨⟨hAC.1, hCB hAC.2⟩, hPc⟩
        rw [h0] at this
        exact this
      rw [L.S_empty_of h0, L.S_empty_of h0']
      simp only [ENNReal.zero_div, mul_zero]
    · rw [← heq]
      have e1 : B ∩ C = C := Set.inter_eq_right.2 hCB
      have e2 : A' ∩ B = B := Set.inter_eq_right.2 hBA
      have e3 : A' ∩ C = C := Set.inter_eq_right.2 (hCB.trans hBA)
      rw [e1, e2, e3]
      have hpos : L.S (B ∩ L.cls (L.key A' hA')) ≠ 0 := heq ▸ L.S_cls_pos B hB'
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc _ (L.S _),
        ENNReal.inv_mul_cancel hpos (L.S_cls_ne_top _ _), one_mul]

end Infra

end SelectiveDisclosure


/-! Refined generic lexicographic CPS (deviating experiments record their outcome), part 1: path factorization of the play law and deviation
signatures. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- a sender action at a position of the play -/
inductive SAct (Θ : Type*) where
  | exp (σ : Experiment Θ) (o : ℕ)
  | stop
  | disc (D : Finset ℕ)

/-- a deviation signature: positions and actions that have probability zero -/
abbrev Sig (Θ : Type*) := List (ℕ × SAct Θ)

/-- product of the step probabilities along `ys` after the history `pre` -/
noncomputable def stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys

/-- the probability of the sender history `h` (initial pair first) -/
noncomputable def pathProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r

theorem addRun_factor (G : SenderStrategy Θ) (θ : Θ) (t m : ℕ) :
    ∀ (ys pre hs : Hist Θ), pre ++ ys <+: hs →
      G.addRun θ t (m + ys.length) pre hs =
        stepProb G θ t pre ys * G.addRun θ t m (pre ++ ys) hs := by
  intro ys
  induction ys with
  | nil => intro pre hs _; simp [stepProb]
  | cons y ys ih =>
    intro pre hs hpre
    have hpre' : pre ++ [y] ++ ys <+: hs := by simpa using hpre
    have h1 : m + (y :: ys).length = (m + ys.length) + 1 := by simp; omega
    rw [h1, addRun_step G θ t (m + ys.length) pre hs y
      ((List.prefix_append (pre ++ [y]) ys).trans hpre'), ih (pre ++ [y]) hs hpre']
    simp only [stepProb, List.append_assoc, List.singleton_append]
    ring

theorem playLaw_node (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs) :
    playLaw E p G P = E.prior θ * p t * pathProb G θ t h * nodeLaw G θ t h P := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨zs, hz⟩ := hpre
  rw [playLaw_apply, nodeLaw_apply G θ t _ P hθ ht, ← hz, List.cons_append, fullHistLaw_cons, hθ, ht]
  have hl : t = (t + 1 - (x0 :: r).length) + r.length := by simp at hlen ⊢; omega
  rw [show (x0 :: (r ++ zs)) = [x0] ++ r ++ zs by simp]
  have hA := addRun_factor G θ t (t + 1 - (x0 :: r).length) r [x0] ([x0] ++ r ++ zs)
    (List.prefix_append _ _)
  rw [← hl] at hA
  rw [hA]
  simp only [pathProb, List.singleton_append]
  ring

theorem nodeLaw_child (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (x : Experiment Θ × ℕ) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hpre : h ++ [x] <+: P.hs) :
    nodeLaw G θ t h P = G.next t h (some x.1) * x.1 θ x.2 * nodeLaw G θ t (h ++ [x]) P := by
  rw [nodeLaw_apply G θ t _ P hθ ht, nodeLaw_apply G θ t _ P hθ ht]
  have : t + 1 - h.length = (t + 1 - (h ++ [x]).length) + 1 := by simp; omega
  rw [this, addRun_step G θ t _ h P.hs x hpre]
  ring

theorem nodeLaw_stop (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.next t h none * G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP]
  have : t + 1 - h.length = (t - h.length) + 1 := by omega
  rw [this, addRun_self]

theorem nodeLaw_full (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length = t + 1)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP, hlen, Nat.sub_self]
  simp [SenderStrategy.addRun]

/-- two strategies agreeing on all histories extending `h` (from length `h.length` on) have the
same continuation law -/
theorem addRun_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (n : ℕ)
    (hnext : ∀ h' : Hist Θ, n ≤ h'.length → G.next t h' = G'.next t h') :
    ∀ (m : ℕ) (h : Hist Θ), n ≤ h.length → G.addRun θ t m h = G'.addRun θ t m h := by
  intro m
  induction m with
  | zero => intro h _; rfl
  | succ m ih =>
    intro h hh
    simp only [SenderStrategy.addRun]
    rw [hnext h hh]
    congr 1
    funext o
    cases o with
    | none => rfl
    | some σ =>
      simp only
      congr 1
      funext s
      exact ih _ (by simp; omega)

theorem nodeLaw_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hnext : ∀ h' : Hist Θ, h.length ≤ h'.length → G.next t h' = G'.next t h')
    (hdisc : ∀ h' : Hist Θ, h.length ≤ h'.length → G.disclose t h' = G'.disclose t h') :
    nodeLaw G θ t h = nodeLaw G' θ t h := by
  unfold nodeLaw
  rw [addRun_congr G G' θ t h.length hnext _ h le_rfl]
  ext P
  simp only [PMF.bind_apply]
  refine tsum_congr fun hs => ?_
  by_cases hq : G'.addRun θ t (t + 1 - h.length) h hs = 0
  · simp [hq]
  · rw [hdisc hs (addRun_support G' θ t _ h hs hq).1.length_le]

/-! ### Deviation signatures -/

/-- deviations among the additional experiments `ys` run after `pre` -/
noncomputable def expDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → Sig Θ
  | _, [] => []
  | pre, y :: ys => (if G.next t pre (some y.1) = 0 then [(pre.length, SAct.exp y.1 y.2)] else []) ++
      expDevs G t (pre ++ [y]) ys

/-- deviations among the experiments of the sender history `h` -/
noncomputable def prefDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Sig Θ
  | [] => []
  | x0 :: r => (if G.init x0.1 = 0 then [(0, SAct.exp x0.1 x0.2)] else []) ++ expDevs G t [x0] r

/-- a stopping deviation -/
noncomputable def stopDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) : Sig Θ :=
  if hs.length ≤ t ∧ G.next t hs none = 0 then [(hs.length, SAct.stop)] else []

/-- a disclosure deviation -/
noncomputable def discDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  if G.disclose t hs D = 0 then [(hs.length, SAct.disc D)] else []

/-- the deviation signature of a play -/
noncomputable def devs (G : SenderStrategy Θ) (P : Play Θ) : Sig Θ :=
  prefDevs G P.t P.hs ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D

theorem expDevs_append (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre zs : Hist Θ),
      expDevs G t pre (ys ++ zs) = expDevs G t pre ys ++ expDevs G t (pre ++ ys) zs := by
  intro ys
  induction ys with
  | nil => intro pre zs; simp [expDevs]
  | cons y ys ih =>
    intro pre zs
    simp only [List.cons_append, expDevs, ih, List.append_assoc, List.singleton_append, List.nil_append]

theorem prefDevs_append (G : SenderStrategy Θ) (t : ℕ) (h zs : Hist Θ) (hne : h ≠ []) :
    prefDevs G t (h ++ zs) = prefDevs G t h ++ expDevs G t h zs := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, prefDevs, expDevs_append, List.append_assoc, List.singleton_append, List.nil_append]

theorem expDevs_nil_of_stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≠ 0 → expDevs G t pre ys = [] := by
  intro ys
  induction ys with
  | nil => intro pre _; rfl
  | cons y ys ih =>
    intro pre hne
    simp only [stepProb, ne_eq, mul_eq_zero, not_or] at hne
    simp only [expDevs, hne.1.1, if_false, List.nil_append]
    exact ih _ hne.2

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 2: the forced strategy of a deviation signature. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

open Classical in
/-- the strategy that plays the deviations of `s` at their positions and follows `G` elsewhere -/
noncomputable def forced (G : SenderStrategy Θ) (s : Sig Θ) : SenderStrategy Θ where
  init := if hx : ∃ σ o, (0, SAct.exp σ o) ∈ s then PMF.pure hx.choose else G.init
  next t h := if hx : ∃ σ o, (h.length, SAct.exp σ o) ∈ s then PMF.pure (some hx.choose)
    else if (h.length, SAct.stop) ∈ s then PMF.pure none else G.next t h
  disclose t hs := if hx : ∃ D, (hs.length, SAct.disc D) ∈ s then PMF.pure hx.choose
    else G.disclose t hs

theorem forced_init_of (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 ≠ 0) :
    (forced G s).init = G.init := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨σ, o, hσ⟩
  exact hs _ hσ rfl

theorem forced_init_exp (G : SenderStrategy Θ) (s : Sig Θ) (σ : Experiment Θ) (o : ℕ)
    (hmem : (0, SAct.exp σ o) ∈ s) (huniq : ∀ e ∈ s, e.1 = 0 → e = (0, SAct.exp σ o)) :
    (forced G s).init = PMF.pure σ := by
  simp only [forced]
  have hx : ∃ σ' o', (0, SAct.exp σ' o') ∈ s := ⟨σ, o, hmem⟩
  rw [dif_pos hx]
  obtain ⟨o', ho'⟩ := hx.choose_spec
  have := huniq _ ho' rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this.1]

theorem forced_next_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hs : ∀ e ∈ s, e.1 ≠ h.length) : (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg]
  · intro hm; exact hs _ hm rfl
  · rintro ⟨σ, o, hσ⟩; exact hs _ hσ rfl

theorem forced_next_exp (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (σ : Experiment Θ) (o : ℕ) (hmem : (h.length, SAct.exp σ o) ∈ s)
    (huniq : ∀ e ∈ s, e.1 = h.length → e = (h.length, SAct.exp σ o)) :
    (forced G s).next t h = PMF.pure (some σ) := by
  simp only [forced]
  have hx : ∃ σ' o', (h.length, SAct.exp σ' o') ∈ s := ⟨σ, o, hmem⟩
  rw [dif_pos hx]
  obtain ⟨o', ho'⟩ := hx.choose_spec
  have := huniq _ ho' rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this.1]

theorem forced_next_stop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hmem : (h.length, SAct.stop) ∈ s) (hnoexp : ∀ σ o, (h.length, SAct.exp σ o) ∉ s) :
    (forced G s).next t h = PMF.pure none := by
  simp only [forced]
  rw [dif_neg, if_pos hmem]
  rintro ⟨σ, o, hσ⟩; exact hnoexp σ o hσ

theorem forced_next_nostop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hstop : (h.length, SAct.stop) ∉ s) (hnoexp : ∀ σ o, (h.length, SAct.exp σ o) ∉ s) :
    (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg hstop]
  rintro ⟨σ, o, hσ⟩; exact hnoexp σ o hσ

theorem forced_disc_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ)
    (hno : ∀ D, (hs.length, SAct.disc D) ∉ s) : (forced G s).disclose t hs = G.disclose t hs := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨D, hD⟩; exact hno D hD

theorem forced_disc_dev (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hmem : (hs.length, SAct.disc D) ∈ s)
    (huniq : ∀ D', (hs.length, SAct.disc D') ∈ s → D' = D) :
    (forced G s).disclose t hs = PMF.pure D := by
  simp only [forced]
  have hx : ∃ D', (hs.length, SAct.disc D') ∈ s := ⟨D, hmem⟩
  rw [dif_pos hx, huniq _ hx.choose_spec]

/-! ### Positions -/

theorem expDevs_pos (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), ∀ e ∈ expDevs G t pre ys,
      pre.length ≤ e.1 ∧ e.1 < pre.length + ys.length := by
  intro ys
  induction ys with
  | nil => intro pre e he; simp [expDevs] at he
  | cons y ys ih =>
    intro pre e he
    simp only [expDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he with h0
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := ih _ e he
      simp at this ⊢; omega

theorem prefDevs_pos (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) :
    ∀ e ∈ prefDevs G t h, e.1 < h.length := by
  intro e he
  cases h with
  | nil => simp [prefDevs] at he
  | cons x0 r =>
    simp only [prefDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := expDevs_pos G t r [x0] e he
      simp at this ⊢; omega

theorem prefDevs_snoc (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    prefDevs G t (h ++ [y]) = prefDevs G t h ++
      (if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1 y.2)] else []) := by
  rw [prefDevs_append G t h [y] hne]
  simp [expDevs]

/-! ### Path probabilities -/

theorem stepProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ) (y : Experiment Θ × ℕ),
      stepProb G θ t pre (ys ++ [y]) =
        stepProb G θ t pre ys * G.next t (pre ++ ys) (some y.1) * y.1 θ y.2 := by
  intro ys
  induction ys with
  | nil => intro pre y; simp [stepProb]
  | cons z ys ih =>
    intro pre y
    simp only [List.cons_append, stepProb, ih, List.append_assoc, List.singleton_append,
      List.nil_append]
    ring

theorem pathProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    pathProb G θ t (h ++ [y]) = pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, pathProb, stepProb_append, List.singleton_append, List.nil_append]
  ring

theorem stepProb_congr (G G' : SenderStrategy Θ) (θ : Θ) (t n : ℕ) :
    ∀ (ys pre : Hist Θ), pre.length + ys.length ≤ n →
      (∀ h' : Hist Θ, h'.length < n → G.next t h' = G'.next t h') →
      stepProb G θ t pre ys = stepProb G' θ t pre ys := by
  intro ys
  induction ys with
  | nil => intro pre _ _; rfl
  | cons y ys ih =>
    intro pre hl hnext
    simp only [stepProb]
    rw [hnext pre (by simp at hl; omega), ih _ (by simp at hl ⊢; omega) hnext]

theorem pathProb_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hinit : G.init = G'.init)
    (hnext : ∀ h' : Hist Θ, h'.length < h.length → G.next t h' = G'.next t h') :
    pathProb G θ t h = pathProb G' θ t h := by
  cases h with
  | nil => rfl
  | cons x0 r =>
    simp only [pathProb, hinit]
    rw [stepProb_congr G G' θ t (x0 :: r).length r [x0] (by simp; omega) hnext]

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 3: positivity and support of the forced play laws. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem pathProb_forced_ne_zero (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ l : Sig Θ, (∀ e ∈ l, h.length ≤ e.1) →
      pathProb (forced G (prefDevs G t h ++ l)) θ t h ≠ 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ hpos l hl
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb, stepProb, mul_one]
      have hy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
      refine mul_ne_zero ?_ hy
      simp only [List.nil_append, List.length_singleton] at hl
      by_cases h0 : G.init y.1 = 0
      · have hpd : prefDevs G t [y] = [(0, SAct.exp y.1 y.2)] := by simp [prefDevs, expDevs, h0]
        rw [hpd, forced_init_exp G _ y.1 y.2 (by simp)]
        · simp
        · intro e he he0
          simp only [List.singleton_append, List.mem_cons] at he
          rcases he with he | he
          · exact he
          · have := hl e he; omega
      · have hpd : prefDevs G t [y] = [] := by simp [prefDevs, expDevs, h0]
        rw [hpd, List.nil_append, forced_init_of G l (fun e he => by have := hl e he; omega)]
        exact h0
    · rw [pathProb_append _ θ t h hh y]
      have hpd := prefDevs_snoc G t h hh y
      set B : Sig Θ := if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1 y.2)] else [] with hB
      rw [hpd, List.append_assoc]
      have hBl : ∀ e ∈ B ++ l, h.length ≤ e.1 := by
        intro e he
        rcases List.mem_append.1 he with he | he
        · rw [hB] at he; split_ifs at he
          · simp only [List.mem_singleton] at he; subst he; exact le_rfl
          · simp at he
        · have := hl e he; simp at this; omega
      refine mul_ne_zero (mul_ne_zero (ih hh (fun x hx => hpos x (by simp [hx])) _ hBl) ?_)
        (hpos y (by simp))
      have hpre := prefDevs_pos G t h
      by_cases hg : G.next t h (some y.1) = 0
      · have hBe : B = [(h.length, SAct.exp y.1 y.2)] := by rw [hB, if_pos hg]
        rw [forced_next_exp G _ t h y.1 y.2 (by rw [hBe]; simp)]
        · simp
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe] at he
            rcases List.mem_append.1 he with he | he
            · simpa using he
            · have := hl e he; simp at this; omega
      · have hBe : B = [] := by rw [hB, if_neg hg]
        rw [forced_next_of G _ t h]
        · exact hg
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe, List.nil_append] at he
            have := hl e he; simp at this; omega

theorem devs_pos_ge (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    ∀ e ∈ stopDevs G t hs ++ discDevs G t hs D, e.1 = hs.length := by
  intro e he
  simp only [stopDevs, discDevs, List.mem_append] at he
  rcases he with he | he <;> split_ifs at he <;> simp_all

/-- the forced law of a feasible play's own signature charges it -/
theorem playLaw_forced_ne_zero (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (P : Play Θ) (hP : Feasible p P) : playLaw E p (forced G (devs G P)) P ≠ 0 := by
  obtain ⟨hpt, hne, hlen, hpos, hD⟩ := hP
  set s := devs G P with hs
  have hs' : s = prefDevs G P.t P.hs ++ (stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D) := by
    rw [hs, devs, List.append_assoc]
  rw [playLaw_node E p _ P.θ P.t P.hs hne hlen P rfl rfl (List.prefix_refl _)]
  have hpre := prefDevs_pos G P.t P.hs
  have hl := devs_pos_ge G P.t P.hs P.D
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos _) hpt) ?_) ?_
  · rw [hs']
    exact pathProb_forced_ne_zero G P.θ P.t P.hs hne hpos _ (fun e he => (hl e he).ge)
  · -- disclosure factor
    have hdisc : (forced G s).disclose P.t P.hs P.D ≠ 0 := by
      by_cases hd : G.disclose P.t P.hs P.D = 0
      · rw [forced_disc_dev G s P.t P.hs P.D]
        · simp
        · rw [hs']; simp [discDevs, hd]
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs] at h1; exact h1.2
      · rw [forced_disc_of]
        · exact hd
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs, hd] at h1
    rcases Nat.lt_or_ge P.hs.length (P.t + 1) with hlt | hge
    · rw [nodeLaw_stop _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      refine mul_ne_zero ?_ hdisc
      have hnoexp : ∀ σ o, (P.hs.length, SAct.exp σ o) ∉ s := by
        intro σ o hσ
        rw [hs'] at hσ
        simp only [List.mem_append] at hσ
        rcases hσ with h1 | h1 | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs] at h1
        · simp [discDevs] at h1
      by_cases hn : G.next P.t P.hs none = 0
      · rw [forced_next_stop G s P.t P.hs ?_ hnoexp]
        · simp
        · rw [hs']; simp [stopDevs, hn]; omega
      · rw [forced_next_nostop G s P.t P.hs ?_ hnoexp]
        · exact hn
        · intro h1
          rw [hs'] at h1
          simp only [List.mem_append] at h1
          rcases h1 with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs, hn] at h1
          · simp [discDevs] at h1
    · rw [nodeLaw_full _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      exact hdisc

/-- the forced law of a node's prefix signature agrees with `G` after the node -/
theorem nodeLaw_forced_prefix (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeLaw (forced G (prefDevs G t h)) θ t h = nodeLaw G θ t h := by
  have hpre := prefDevs_pos G t h
  apply nodeLaw_congr
  · intro h' hh'
    exact forced_next_of G _ t h' (fun e he he' => by have := hpre e he; omega)
  · intro h' hh'
    exact forced_disc_of G _ t h' (fun D hD => by have := hpre _ hD; simp at this; omega)

/-- support: a play through the node `(θ, t, h)` charged by the forced law of `h`'s prefix
signature follows `G` after `h` -/
theorem devs_of_support (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs)
    (hPL : playLaw E p (forced G (prefDevs G t h)) P ≠ 0) : devs G P = prefDevs G t h := by
  rw [playLaw_node E p _ θ t h hne hlen P hθ ht hpre, nodeLaw_forced_prefix] at hPL
  have hN : nodeLaw G θ t h P ≠ 0 := fun h0 => hPL (by rw [h0, mul_zero])
  rw [nodeLaw_apply G θ t h P hθ ht] at hN
  have hA : G.addRun θ t (t + 1 - h.length) h P.hs ≠ 0 := fun h0 => hN (by rw [h0, zero_mul])
  have hDd : G.disclose t P.hs P.D ≠ 0 := fun h0 => hN (by rw [h0, mul_zero])
  obtain ⟨ys, hys⟩ := hpre
  have hsupp := addRun_support G θ t _ h P.hs hA
  rw [← hys] at hsupp hA
  simp only [List.length_append] at hsupp
  have hm : t + 1 - h.length = (t + 1 - h.length - ys.length) + ys.length := by omega
  rw [hm, addRun_factor G θ t _ ys h _ (List.prefix_refl _)] at hA
  have hstep : stepProb G θ t h ys ≠ 0 := fun h0 => hA (by rw [h0, zero_mul])
  have hrest : G.addRun θ t (t + 1 - h.length - ys.length) (h ++ ys) (h ++ ys) ≠ 0 :=
    fun h0 => hA (by rw [h0, mul_zero])
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne, expDevs_nil_of_stepProb G θ t ys h hstep]
  have hstop : stopDevs G t (h ++ ys) = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨hl, hz⟩
    have : t + 1 - h.length - ys.length = (t - h.length - ys.length) + 1 := by
      simp at hl; omega
    rw [this, addRun_self] at hrest
    exact hrest hz
  have hdisc : discDevs G t (h ++ ys) P.D = [] := by
    unfold discDevs; rw [if_neg]; rw [hys]; exact hDd
  rw [hstop, hdisc]
  simp

/-- support for disclosure nodes -/
theorem devs_of_support_disc (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ)
    (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hP : P.hs = hs)
    (hPL : playLaw E p (forced G (prefDevs G t hs ++ stopDevs G t hs)) P ≠ 0) :
    devs G P = prefDevs G t hs ++ stopDevs G t hs := by
  have hpre := prefDevs_pos G t hs
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])] at hPL
  have hN : nodeLaw (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs P ≠ 0 :=
    fun h0 => hPL (by rw [h0, mul_zero])
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs =
      G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  have hDd : G.disclose t hs P.D ≠ 0 := by
    rcases Nat.lt_or_ge hs.length (t + 1) with hlt | hge
    · rw [nodeLaw_stop _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact fun h0 => hN (by rw [h0, mul_zero])
    · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact hN
  unfold devs
  rw [ht, hP]
  have : discDevs G t hs P.D = [] := by unfold discDevs; rw [if_neg hDd]
  rw [this, List.append_nil]

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 4: the lexicographic data of a ranked signature system and the
weights of node sets. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- a ranking of deviation signatures (with the sender's type) into a well-order -/
structure GenRank (Θ : Type*) (K : Type*) [LinearOrder K] where
  κ' : ℕ → Sig Θ → K
  inj : ∀ t t' s s', κ' t s = κ' t' s' → s = s'
  mono : ∀ t s l, l ≠ [] → κ' t s < κ' t (s ++ l)
  share : ∀ t t' s, (∀ e ∈ s, e.1 = 0) → κ' t s = κ' t' s

/-- disclosure choices lie in `{1, …, k − 1}` -/
def WellFormed (G : SenderStrategy Θ) : Prop :=
  ∀ t hs D, G.disclose t hs D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- the lexicographic data of a ranked signature system -/
noncomputable def genLex (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) : LexData Θ K p where
  κ P := R.κ' P.t (devs G P)
  w P := playLaw E p (forced G (devs G P)) P
  pos P hP := playLaw_forced_ne_zero E p G P hP
  fin k := by
    by_cases hk : ∃ P0, P0 ∈ feasibleSet p ∧ R.κ' P0.t (devs G P0) = k
    · obtain ⟨P0, -, hP0⟩ := hk
      refine ne_top_of_le_ne_top (b := ∑' P, playLaw E p (forced G (devs G P0)) P) ?_ ?_
      · rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
      · refine ENNReal.tsum_le_tsum fun P => ?_
        by_cases hP : P ∈ {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}
        · rw [Set.indicator_of_mem hP]
          have := R.inj _ _ _ _ (hP.2.trans hP0.symm)
          rw [this]
        · rw [Set.indicator_of_notMem hP]; exact bot_le
    · have : ∀ P, ({P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}).indicator
          (fun P => playLaw E p (forced G (devs G P)) P) P = 0 := by
        intro P
        exact Set.indicator_of_notMem (s := {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k})
          (fun hP => hk ⟨P, hP⟩) _
      simp only [this, tsum_zero]; exact ENNReal.zero_ne_top

variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem genLex_S_cls (X : Set (Play Θ)) (t : ℕ) (s : Sig Θ) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) =
      ∑' P, (X ∩ (genLex E p G R).cls (R.κ' t s)).indicator
        (fun P => playLaw E p (forced G s) P) P := by
  unfold LexData.S
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ X ∩ (genLex E p G R).cls (R.κ' t s)
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    have := R.inj _ _ _ _ hP.2.2
    simp only [genLex, this]
  · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP]

theorem mem_cls_iff (k : K) (P : Play Θ) :
    P ∈ (genLex E p G R).cls k ↔ P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k := Iff.rfl

theorem pathProb_eq_zero_of (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∃ x ∈ h, x.1 θ x.2 = 0) → pathProb G θ t h = 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ ⟨x, hx, hx0⟩
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      simp [pathProb, stepProb, hx0]
    · rw [pathProb_append _ θ t h hh y]
      rcases List.mem_append.1 hx with hx | hx
      · rw [ih hh ⟨x, hx, hx0⟩]; simp
      · simp only [List.mem_singleton] at hx; subst hx; rw [hx0, mul_zero]

/-- the continuation law from a node with positive outcomes lives on the node -/
theorem nodeLaw_mem' (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) {P : Play Θ}
    (hP : nodeLaw G θ t h P ≠ 0) : P ∈ nodeSet p θ t h := by
  obtain ⟨hθ, ht, hadd, hdisc⟩ := nodeLaw_support G θ t h hP
  obtain ⟨hpre, hl, hpos'⟩ := addRun_support G θ t _ h P.hs hadd
  refine ⟨⟨by rw [ht]; exact hpt, fun h0 => hne (List.prefix_nil.1 (h0 ▸ hpre)),
    by rw [ht]; omega, fun x hx => hθ ▸ hpos' hpos x hx, hwf _ _ _ hdisc⟩, hθ, ht, hpre⟩

theorem sum_node_nodeLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) :
    ∑' P, (nodeSet p θ t h).indicator (nodeLaw G θ t h) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact nodeLaw_mem' p G hwf hne hlen hpt hpos ((PMF.mem_support_iff _ _).1 hP)

/-- weight of a subset of a node in the node's first class -/
theorem genLex_S_sub_node {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ nodeSet p θ t h) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      ∑' P, X.indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P := by
  rw [genLex_S_cls]
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · rw [Set.indicator_of_mem hPX]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from fun h' => hPc h'.2)]
      by_contra hc
      obtain ⟨hF, hθ, ht, hpre⟩ := hX hPX
      have hd := devs_of_support E p G θ t h hne hlen P hθ ht hpre (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
      from fun h' => hPX h'.1), Set.indicator_of_notMem hPX]

theorem sum_node_playLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    ∑' P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  have hpt : ∀ P ∈ nodeSet p θ t h, playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * nodeLaw G θ t h P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2, nodeLaw_forced_prefix]
  have : ∀ P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (nodeSet p θ t h).indicator (nodeLaw G θ t h) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf hne hlen hpt0 hpos, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t h hne hpos]
    simp

/-- the weight of a node in its first class -/
theorem genLex_S_node (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    (genLex E p G R).S (nodeSet p θ t h ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  rw [genLex_S_sub_node E p G R hne hlen _ subset_rfl, sum_node_playLaw E p G hwf hne hlen]

/-- the weight of a child node in the parent's first class -/
theorem genLex_S_child (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t) (x : Experiment Θ × ℕ) :
    (genLex E p G R).S (nodeSet p θ t (h ++ [x]) ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) := by
  have hsub : nodeSet p θ t (h ++ [x]) ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h [x]).trans hQ.2.2.2⟩
  rw [genLex_S_sub_node E p G R hne (by omega) _ hsub]
  have hpt : ∀ P ∈ nodeSet p θ t (h ++ [x]), playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) * nodeLaw G θ t (h ++ [x]) P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1
      ((List.prefix_append h [x]).trans hP.2.2.2), nodeLaw_forced_prefix,
      nodeLaw_child G θ t h hlen x P hP.2.1 hP.2.2.1 hP.2.2.2]
    ring
  have : ∀ P, (nodeSet p θ t (h ++ [x])).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) *
        (nodeSet p θ t (h ++ [x])).indicator (nodeLaw G θ t (h ++ [x])) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t (h ++ [x])
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ y ∈ h ++ [x], y.1 θ y.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf (by simp) (by simp; omega) hpt0 hpos, mul_one]
  · push_neg at hpos
    obtain ⟨y, hy, hy0⟩ := hpos
    rcases List.mem_append.1 hy with hy | hy
    · rw [pathProb_eq_zero_of _ θ t h hne ⟨y, hy, hy0⟩]; simp
    · simp only [List.mem_singleton] at hy; subst hy; rw [hy0]; simp

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 5: first classes and the transition conditions. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem ennreal_mul_div_self {a b : ENNReal} (h0 : a ≠ 0) (h1 : a ≠ ⊤) : a * b / a = b :=
  ((ENNReal.eq_div_iff h0 h1).2 rfl).symm

theorem forced_nil (G : SenderStrategy Θ) : forced G [] = G := by
  cases G
  simp [forced]

theorem stepProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≤ 1 := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb]
  | cons y ys ih =>
    intro pre
    simp only [stepProb]
    calc G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys
        ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact ih _
      _ = 1 := by simp

theorem pathProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≤ 1 := by
  cases h with
  | nil => simp [pathProb]
  | cons x0 r =>
    simp only [pathProb]
    calc G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact stepProb_le_one _ _ _ _ _
      _ = 1 := by simp

theorem pathProb_ne_top (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pathProb_le_one G θ t h)

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

/-- the conditional law is a ratio of class weights once the first class is identified -/
theorem genLex_nu_eq (B C : Set (Play Θ)) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu B C =
      (genLex E p G R).S (B ∩ C ∩ (genLex E p G R).cls (R.κ' t s)) /
        (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) := by
  have hex : ∃ P, P ∈ B ∩ (genLex E p G R).cls (R.κ' t s) := by
    by_contra hc
    push_neg at hc
    apply hS
    unfold LexData.S
    exact ENNReal.tsum_eq_zero.2 fun P => Set.indicator_of_notMem (hc P) _
  obtain ⟨P, hPB, hPc⟩ := hex
  have hB : (B ∩ feasibleSet p).Nonempty := ⟨P, hPB, hPc.1⟩
  have hkey : (genLex E p G R).key B hB = R.κ' t s := by
    apply LexData.key_eq
    · exact ⟨P, ⟨hPB, hPc.1⟩, hPc.2⟩
    · intro Q hQ
      obtain ⟨l, hl, hk⟩ := hmin Q hQ
      show R.κ' t s ≤ R.κ' Q.t (devs G Q)
      rw [hl, ← hk]
      rcases eq_or_ne l [] with h0 | h0
      · rw [h0, List.append_nil]
      · exact (R.mono _ _ _ h0).le
  rw [LexData.nu_eq _ B C hB, hkey]

theorem node_hmin {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) :
    ∀ P ∈ nodeSet p θ t h ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
  intro P hP
  obtain ⟨⟨hF, hθ, ht, ys, hys⟩, -⟩ := hP
  refine ⟨expDevs G t h ys ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D, ?_, by rw [ht]⟩
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne]
  simp only [List.append_assoc]

theorem node_W_ne_zero {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hN : (nodeSet p θ t h).Nonempty) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  refine mul_ne_zero (mul_ne_zero (E.prior_pos θ) (hQt ▸ hQF.1)) ?_
  have := pathProb_forced_ne_zero G θ t h hne
    (fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)) [] (by simp)
  rwa [List.append_nil] at this

theorem node_W_ne_top {θ : Θ} {t : ℕ} {h : Hist Θ} :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (pathProb_ne_top _ _ _ _)

theorem node_len {θ : Θ} {t : ℕ} {h : Hist Θ} (hN : (nodeSet p θ t h).Nonempty) :
    h.length ≤ t + 1 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have := hQpre.length_le
  have := hQF.2.2.1
  omega

/-- `IsInduced.exp` for the generic lexicographic CPS -/
theorem genLex_exp (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ) (s : ℕ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ t (h ++ [(σ, s)])) =
      G.next t h (some σ) * σ θ s := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hsub : nodeSet p θ t h ∩ nodeSet p θ t (h ++ [(σ, s)]) = nodeSet p θ t (h ++ [(σ, s)]) :=
    Set.inter_eq_right.2
      (fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h _).trans hQ.2.2.2⟩)
  rw [hsub, genLex_S_child E p G R hwf hne hlen, hS]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)

/-- the sum over a disclosure node of a function of the disclosed set -/
theorem tsum_discSet {θ : Θ} {t : ℕ} {hs : Hist Θ} (hpt : p t ≠ 0) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0) (f : Finset ℕ → ENNReal)
    (hf : ∀ D, f D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)) :
    ∑' P, (discSet p θ t hs).indicator (fun P => f P.D) P = ∑' D, f D := by
  let g : Finset ℕ → Play Θ := fun D => ⟨θ, t, hs, D⟩
  have hg : Function.Injective g := fun D D' h => by simp only [g, Play.mk.injEq] at h; exact h.2.2.2
  rw [← hg.tsum_eq]
  · refine tsum_congr fun D => ?_
    by_cases hD : D ⊆ Finset.Icc 1 (hs.length - 1)
    · rw [Set.indicator_of_mem (show g D ∈ discSet p θ t hs from
        ⟨⟨hpt, hne, hlen, hpos, hD⟩, rfl, rfl, rfl⟩)]
    · rw [Set.indicator_of_notMem (show g D ∉ discSet p θ t hs from fun h' => hD h'.1.2.2.2.2)]
      by_contra hc
      exact hD (hf D (Ne.symm hc))
  · intro P hP
    have hPm : P ∈ discSet p θ t hs := by
      by_contra hc; exact hP (Set.indicator_of_notMem hc _)
    obtain ⟨-, hθ, ht, hhs⟩ := hPm
    refine ⟨P.D, ?_⟩
    obtain ⟨θ', t', hs', D'⟩ := P
    simp only at hθ ht hhs
    simp [g, hθ, ht, hhs]

/-- `IsInduced.stop` for the generic lexicographic CPS -/
theorem genLex_stop (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (discSet p θ t h) = G.next t h none := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hdsub : discSet p θ t h ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, by rw [hQ.2.2.2]⟩
  rw [Set.inter_eq_right.2 hdsub, genLex_S_sub_node E p G R hne (by omega) _ hdsub, hS]
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)
  have heq : ∀ P, (discSet p θ t h).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * G.next t h none *
        (discSet p θ t h).indicator (fun P => G.disclose t h P.D) P := by
    intro P
    by_cases hP : P ∈ discSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP,
        playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1 (by rw [hP.2.2.2]),
        nodeLaw_forced_prefix, nodeLaw_stop G θ t h hlen P hP.2.1 hP.2.2.1 hP.2.2.2]
      ring
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [heq]
  rw [ENNReal.tsum_mul_left, tsum_discSet p hpt hne (by omega) hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 6: the root, initial and disclosure conditions. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem prefDevs_single (t : ℕ) (x0 : Experiment Θ × ℕ) :
    prefDevs G t [x0] = if G.init x0.1 = 0 then [(0, SAct.exp x0.1 x0.2)] else [] := by
  simp [prefDevs, expDevs]

theorem pathProb_single (θ : Θ) (t : ℕ) (x0 : Experiment Θ × ℕ) :
    pathProb G θ t [x0] = G.init x0.1 * x0.1 θ x0.2 := by
  simp [pathProb, stepProb]

/-- support of the play law of `G` -/
theorem playLaw_support (hwf : WellFormed G) (P : Play Θ) (hP : playLaw E p G P ≠ 0) :
    P ∈ feasibleSet p ∧ devs G P = [] := by
  have hP' := hP
  rw [playLaw_apply] at hP'
  have hpt : p P.t ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  have hfh : G.fullHistLaw P.θ P.t P.hs ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  cases hhs : P.hs with
  | nil => rw [hhs, fullHistLaw_nil] at hfh; exact absurd rfl hfh
  | cons x0 r =>
    rw [hhs, fullHistLaw_cons] at hfh
    have hinit : G.init x0.1 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hnat : x0.1 P.θ x0.2 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hpre : [x0] <+: P.hs := by rw [hhs]; exact List.prefix_cons_inj x0 |>.2 (List.nil_prefix)
    have hlen : [x0].length ≤ P.t + 1 := by simp
    have hpd : prefDevs G P.t [x0] = [] := by rw [prefDevs_single]; simp [hinit]
    have hPL : playLaw E p (forced G (prefDevs G P.t [x0])) P ≠ 0 := by rw [hpd, forced_nil]; exact hP
    have hdev := devs_of_support E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre hPL
    rw [playLaw_node E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre] at hP
    have hN : nodeLaw G P.θ P.t [x0] P ≠ 0 := fun h0 => hP (by rw [h0, mul_zero])
    have hmem := nodeLaw_mem' p G hwf (by simp) hlen hpt
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnat) hN
    exact ⟨hmem.1, hdev.trans hpd⟩

/-- the play law of `G` lives on the feasible plays -/
theorem sum_feasible_playLaw (hwf : WellFormed G) :
    ∑' P, (feasibleSet p).indicator (playLaw E p G) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact (playLaw_support E p G hwf P ((PMF.mem_support_iff _ _).1 hP)).1

/-- the marginal of the play law on `(θ, t)` -/
theorem sum_theta_t_playLaw (θ : Θ) (t : ℕ) :
    ∑' P, {P : Play Θ | P.θ = θ ∧ P.t = t}.indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← PMF.toOuterMeasure_apply]
  unfold playLaw
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single θ]
  · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single t]
    · congr 1
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 ?_, mul_one]
      intro P hP
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ⟨rfl, rfl⟩
    · intro t' ht'
      rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
      rw [Set.disjoint_left]
      intro P hP hPS
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ht' hPS.2
  · intro θ' hθ'
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
    rw [Set.disjoint_left]
    intro P hP hPS
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
    obtain ⟨t', -, hs, -, D, -, rfl⟩ := hP
    exact hθ' hPS.1

theorem sum_root_node (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    ∑' P, (nodeSet p θ t []).indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← sum_theta_t_playLaw E p G θ t]
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ nodeSet p θ t []
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
      from ⟨hP.2.1, hP.2.2.1⟩)]
  · rw [Set.indicator_of_notMem hP]
    by_cases hS : P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
    · rw [Set.indicator_of_mem hS]
      by_contra hc
      exact hP ⟨(playLaw_support E p G hwf P (Ne.symm hc)).1, hS.1, hS.2, List.nil_prefix⟩
    · rw [Set.indicator_of_notMem hS]

/-- weight of a set of feasible plays in the root class -/
theorem genLex_S_root (hwf : WellFormed G) (t : ℕ) (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) :
    (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t [])) =
      ∑' P, B.indicator (playLaw E p G) P := by
  rw [genLex_S_cls, forced_nil]
  refine tsum_congr fun P => ?_
  by_cases hPB : P ∈ B
  · rw [Set.indicator_of_mem hPB]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t [])
    · rw [Set.indicator_of_mem (show P ∈ B ∩ (genLex E p G R).cls (R.κ' t []) from ⟨hPB, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
        fun h' => hPc h'.2)]
      by_contra hc
      have hs := (playLaw_support E p G hwf P (Ne.symm hc)).2
      exact hPc ⟨hB hPB, by
        show R.κ' P.t (devs G P) = _
        rw [hs]; exact R.share _ _ _ (by simp)⟩
  · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
      fun h' => hPB h'.1), Set.indicator_of_notMem hPB]

theorem root_hmin (B : Set (Play Θ)) (t : ℕ) :
    ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = [] ++ l ∧ R.κ' P.t [] = R.κ' t [] :=
  fun P _ => ⟨devs G P, rfl, R.share _ _ _ (by simp)⟩

/-- `IsInduced.root` -/
theorem genLex_root (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    (genLex E p G R).nu (feasibleSet p) (nodeSet p θ t []) = E.prior θ * p t := by
  have hS1 := genLex_S_root E p G R hwf t (feasibleSet p) subset_rfl
  rw [sum_feasible_playLaw E p G hwf] at hS1
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact one_ne_zero), hS1,
    div_one, show feasibleSet p ∩ nodeSet p θ t [] = nodeSet p θ t [] from
      Set.inter_eq_right.2 (fun P hP => hP.1),
    genLex_S_root E p G R hwf t _ (fun P hP => hP.1), sum_root_node E p G hwf]

/-- `IsInduced.init` -/
theorem genLex_init (hwf : WellFormed G) (θ : Θ) (t : ℕ) (σ₀ : Experiment Θ) (s₀ : ℕ)
    (hN : (nodeSet p θ t []).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ t [(σ₀, s₀)]) = G.init σ₀ * σ₀ θ s₀ := by
  obtain ⟨Q, hQF, hQθ, hQt, -⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hS1 := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at hS1
  have hW : E.prior θ * p t ≠ 0 := mul_ne_zero (E.prior_pos θ) hpt
  have hWt : E.prior θ * p t ≠ ⊤ := ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact hW), hS1]
  have hsub : nodeSet p θ t [] ∩ nodeSet p θ t [(σ₀, s₀)] = nodeSet p θ t [(σ₀, s₀)] :=
    Set.inter_eq_right.2 (fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1, List.nil_prefix⟩)
  rw [hsub]
  by_cases hinit : G.init σ₀ = 0
  · have h0 : nodeSet p θ t [(σ₀, s₀)] ∩ (genLex E p G R).cls (R.κ' t []) = ∅ := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hP hPc
      have hd := R.inj _ _ _ _ hPc.2
      obtain ⟨-, -, ht, ys, hys⟩ := hP
      unfold devs at hd
      rw [← hys, List.singleton_append, ← List.singleton_append,
        prefDevs_append G _ [(σ₀, s₀)] ys (by simp), prefDevs_single] at hd
      simp [hinit] at hd
    rw [LexData.S_empty_of _ h0, hinit, zero_mul, ENNReal.zero_div]
  · have hpd : prefDevs G t [(σ₀, s₀)] = [] := by rw [prefDevs_single]; simp [hinit]
    have hS2 := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
    rw [hpd, forced_nil, pathProb_single] at hS2
    rw [hS2]
    exact ennreal_mul_div_self hW hWt

/-- the forced law at a disclosure node -/
theorem playLaw_at_disc (s : Sig Θ) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = hs) :
    playLaw E p (forced G s) P = E.prior θ * p t * pathProb (forced G s) θ t hs *
      (if hs.length ≤ t then (forced G s).next t hs none else 1) *
      (forced G s).disclose t hs P.D := by
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])]
  split_ifs with hl
  · rw [nodeLaw_stop _ θ t hs hl P hθ ht hP]; ring
  · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP]; ring

/-- the stop factor of the disclosure class is positive -/
theorem stopF_ne_zero (t : ℕ) (hs : Hist Θ) (l : Sig Θ) (hl : ∀ e ∈ l, ∀ σ o, e ≠ (hs.length, SAct.exp σ o))
    (hl' : ∀ e ∈ l, e ≠ (hs.length, SAct.stop)) :
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs ++ l)).next t hs none
      else 1) ≠ 0 := by
  split_ifs with hlen
  · have hpre := prefDevs_pos G t hs
    have hnoexp : ∀ σ o, (hs.length, SAct.exp σ o) ∉ prefDevs G t hs ++ stopDevs G t hs ++ l := by
      intro σ o hσ
      simp only [List.mem_append] at hσ
      rcases hσ with (h1 | h1) | h1
      · have := hpre _ h1; simp at this
      · simp [stopDevs] at h1
      · exact hl _ h1 σ o rfl
    by_cases hn : G.next t hs none = 0
    · rw [forced_next_stop G _ t hs ?_ hnoexp]
      · simp
      · simp [stopDevs, hn, hlen]
    · rw [forced_next_nostop G _ t hs ?_ hnoexp]
      · exact hn
      · intro h1
        simp only [List.mem_append] at h1
        rcases h1 with (h1 | h1) | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs, hn] at h1
        · exact hl' _ h1 rfl
  · exact one_ne_zero

theorem disc_hmin (θ : Θ) (t : ℕ) (hs : Hist Θ) :
    ∀ P ∈ discSet p θ t hs ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t hs ++ stopDevs G t hs) ++ l ∧
        R.κ' P.t (prefDevs G t hs ++ stopDevs G t hs) =
          R.κ' t (prefDevs G t hs ++ stopDevs G t hs) := by
  intro P hP
  obtain ⟨⟨-, -, ht, hhs⟩, -⟩ := hP
  exact ⟨discDevs G t hs P.D, by unfold devs; rw [ht, hhs], by rw [ht]⟩

/-- the weight of (part of) a disclosure node in its first class -/
theorem genLex_S_disc (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ discSet p θ t hs) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      ∑' P, X.indicator (fun P => E.prior θ * p t *
        pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
        (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none
          else 1) * G.disclose t hs P.D) P := by
  rw [genLex_S_cls]
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs = G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    have hpre := prefDevs_pos G t hs
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · obtain ⟨hF, hθ, ht, hP⟩ := hX hPX
    rw [Set.indicator_of_mem hPX]
    rw [← hfd, ← playLaw_at_disc E p G _ θ t hs hne hlen P hθ ht hP]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ _ from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPc h'.2)]
      by_contra hc
      have hd := devs_of_support_disc E p G θ t hs hne hlen P hθ ht hP (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPX h'.1),
      Set.indicator_of_notMem hPX]

/-- `IsInduced.disc` -/
theorem genLex_disc (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hN : (discSet p θ t hs).Nonempty) :
    (genLex E p G R).nu (discSet p θ t hs) (leafSet p θ t hs D) = G.disclose t hs D := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hlen : hs.length ≤ t + 1 := hQhs ▸ hQt ▸ hQF.2.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set W := E.prior θ * p t * pathProb (forced G s1) θ t hs *
    (if hs.length ≤ t then (forced G s1).next t hs none else 1) with hWdef
  have hW0 : W ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
    · have := pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
        intro e he; simp [stopDevs] at he; rw [he.2])
      exact this
    · have := stopF_ne_zero G t hs [] (by simp) (by simp)
      simpa using this
  have hWt : W ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)) (pathProb_ne_top _ _ _ _)) ?_
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.one_ne_top
  have hS1 := genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl
  have hsum : ∀ X : Set (Play Θ), X ⊆ discSet p θ t hs →
      ∑' P, X.indicator (fun P => W * G.disclose t hs P.D) P =
        W * ∑' P, X.indicator (fun P => G.disclose t hs P.D) P := by
    intro X _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  rw [hsum _ subset_rfl, tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one] at hS1
  rw [genLex_nu_eq E p G R _ _ t s1 (disc_hmin p G R θ t hs) (by rw [hS1]; exact hW0), hS1]
  have hleaf : discSet p θ t hs ∩ leafSet p θ t hs D ⊆ discSet p θ t hs := Set.inter_subset_left
  rw [genLex_S_disc E p G R θ t hs hne hlen _ hleaf, hsum _ hleaf]
  have : ∑' P, (discSet p θ t hs ∩ leafSet p θ t hs D).indicator
      (fun P => G.disclose t hs P.D) P =
      ∑' P, (discSet p θ t hs).indicator
        (fun P => if P.D = D then G.disclose t hs P.D else 0) P := by
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP]
      by_cases hD : P.D = D
      · rw [if_pos hD, Set.indicator_of_mem (show P ∈ discSet p θ t hs ∩ leafSet p θ t hs D from
          ⟨hP, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hD⟩)]
      · rw [if_neg hD, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ leafSet p θ t hs D
          from fun h' => hD h'.2.2.2.2.2)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ _
        from fun h' => hP h'.1)]
  rw [this, tsum_discSet p hpt hne hlen hpos (fun D' => if D' = D then G.disclose t hs D' else 0) (by
    intro D' hD'
    split_ifs at hD' with h1
    · exact hwf _ _ _ hD'
    · exact absurd rfl hD')]
  rw [tsum_ite_eq]
  exact ennreal_mul_div_self hW0 hWt

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 7: the odds conditions and the induced CPS. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem oddsCond_of {ν : ConditionalLaw (Play Θ)} {X Y X' Y' : Set (Play Θ)}
    {qx qy a b a' b' : ENNReal} (h1 : ν (X ∪ Y) X = a / (a + b)) (h2 : ν (X ∪ Y) Y = b / (a + b))
    (h3 : ν (X' ∪ Y') X' = a' / (a' + b')) (h4 : ν (X' ∪ Y') Y' = b' / (a' + b'))
    (hc : a' * qy * b = b' * qx * a) : OddsCond ν X Y X' Y' qx qy := by
  unfold OddsCond
  rw [h1, h2, h3, h4]
  simp only [div_eq_mul_inv]
  calc a' * (a' + b')⁻¹ * qy * (b * (a + b)⁻¹)
      = (a' * qy * b) * ((a' + b')⁻¹ * (a + b)⁻¹) := by ring
    _ = (b' * qx * a) * ((a' + b')⁻¹ * (a + b)⁻¹) := by rw [hc]
    _ = b' * (a' + b')⁻¹ * qx * (a * (a + b)⁻¹) := by ring

theorem oddsCond_self (ν : ConditionalLaw (Play Θ)) (X X' : Set (Play Θ)) (q : ENNReal) :
    OddsCond ν X X X' X' q q := rfl

theorem pathProb_cross (G G' : SenderStrategy Θ) (θ θ' : Θ) (t : ℕ) :
    ∀ h : Hist Θ, pathProb G θ t h * pathProb G' θ' t h =
      pathProb G θ' t h * pathProb G' θ t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => simp [pathProb]
  | append_singleton h y ih =>
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb_single]
      ring
    · rw [pathProb_append _ θ t h hh, pathProb_append _ θ' t h hh, pathProb_append _ θ' t h hh,
        pathProb_append _ θ t h hh]
      calc pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 *
            (pathProb G' θ' t h * G'.next t h (some y.1) * y.1 θ' y.2)
          = (pathProb G θ t h * pathProb G' θ' t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by ring
        _ = (pathProb G θ' t h * pathProb G' θ t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by
            rw [ih]
        _ = _ := by ring

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem genLex_S_union (X Y C : Set (Play Θ)) (hXY : Disjoint X Y) :
    (genLex E p G R).S ((X ∪ Y) ∩ C) = (genLex E p G R).S (X ∩ C) + (genLex E p G R).S (Y ∩ C) := by
  unfold LexData.S
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun P => ?_
  rw [Set.union_inter_distrib_right, Set.indicator_union_of_disjoint]
  exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hXY

theorem nu_of_empty (B C : Set (Play Θ)) (hB : ¬ (B ∩ feasibleSet p).Nonempty) :
    (genLex E p G R).nu B C = 0 := by
  unfold LexData.nu; rw [dif_neg hB]

theorem genLex_pair (X Y : Set (Play Θ)) (hXY : Disjoint X Y) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
      (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu (X ∪ Y) X = (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) ∧
    (genLex E p G R).nu (X ∪ Y) Y = (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) := by
  have hU := genLex_S_union E p G R X Y ((genLex E p G R).cls (R.κ' t s)) hXY
  rw [← hU] at hS
  rw [genLex_nu_eq E p G R _ _ t s hmin hS, genLex_nu_eq E p G R _ _ t s hmin hS, hU,
    Set.inter_eq_right.2 Set.subset_union_left, Set.inter_eq_right.2 Set.subset_union_right]
  exact ⟨rfl, rfl⟩

/-- the odds condition from the weights of two pairs of sets -/
theorem genLex_odds (X Y X' Y' : Set (Play Θ)) (qx qy : ENNReal) (hXY : Disjoint X Y)
    (hXY' : Disjoint X' Y') (t t' : ℕ) (s s' : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hmin' : ∀ P ∈ (X' ∪ Y') ∩ feasibleSet p, ∃ l, devs G P = s' ++ l ∧ R.κ' P.t s' = R.κ' t' s')
    (a b a' b' : ENNReal)
    (ha : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) = a)
    (hb : (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) = b)
    (ha' : (genLex E p G R).S (X' ∩ (genLex E p G R).cls (R.κ' t' s')) = a')
    (hb' : (genLex E p G R).S (Y' ∩ (genLex E p G R).cls (R.κ' t' s')) = b')
    (hne : ((X ∪ Y) ∩ feasibleSet p).Nonempty → a + b ≠ 0)
    (hne' : ((X' ∪ Y') ∩ feasibleSet p).Nonempty → a' + b' ≠ 0)
    (hc : a' * qy * b = b' * qx * a) : OddsCond (genLex E p G R).nu X Y X' Y' qx qy := by
  by_cases h1 : ((X ∪ Y) ∩ feasibleSet p).Nonempty
  · by_cases h2 : ((X' ∪ Y') ∩ feasibleSet p).Nonempty
    · obtain ⟨e1, e2⟩ := genLex_pair E p G R X Y hXY t s hmin (by rw [ha, hb]; exact hne h1)
      have hS' := hne' h2
      rw [← ha', ← hb'] at hS'
      obtain ⟨e3, e4⟩ := genLex_pair E p G R X' Y' hXY' t' s' hmin' hS'
      rw [ha, hb] at e1 e2
      rw [ha', hb'] at e3 e4
      exact oddsCond_of e1 e2 e3 e4 hc
    · unfold OddsCond
      rw [nu_of_empty E p G R _ _ h2, nu_of_empty E p G R _ _ h2]
      simp
  · unfold OddsCond
    rw [nu_of_empty E p G R _ _ h1, nu_of_empty E p G R _ _ h1]
    simp

theorem node_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (h h' : Hist Θ) :
    Disjoint (nodeSet p θ t h) (nodeSet p θ' t h') :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)

theorem nodeW_of_mem {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) {P : Play Θ}
    (hP : P ∈ nodeSet p θ t h) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 :=
  node_W_ne_zero E p G hne ⟨P, hP⟩

/-- `IsInduced.odds_exp` -/
theorem genLex_odds_exp (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ)
    (s : ℕ) (hne : h ≠ []) (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h)
      (nodeSet p θ t (h ++ [(σ, s)])) (nodeSet p θ' t (h ++ [(σ, s)])) (σ θ s) (σ θ' s) := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hne' : h ++ [(σ, s)] ≠ [] := by simp
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (nodeSet p θ t (h ++ [(σ, s)]) ∪ nodeSet p θ' t (h ++ [(σ, s)])) ∩
      feasibleSet p, ∃ l, devs G P = prefDevs G t (h ++ [(σ, s)]) ++ l ∧
        R.κ' P.t (prefDevs G t (h ++ [(σ, s)])) = R.κ' t (prefDevs G t (h ++ [(σ, s)])) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (node_disjoint p hθ t _ _) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).2
  · rw [pathProb_append _ θ t h hne, pathProb_append _ θ' t h hne]
    dsimp only
    have hc := pathProb_cross (forced G (prefDevs G t (h ++ [(σ, s)])))
      (forced G (prefDevs G t h)) θ θ' t h
    set n := (forced G (prefDevs G t (h ++ [(σ, s)]))).next t h (some σ)
    calc E.prior θ * p t * (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h * n * σ θ s) *
          σ θ' s * (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 8: the remaining odds conditions, and every well-formed sender
strategy induces a CPS. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play


variable {Θ : Type u} {A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

/-- the weight of a disclosure node in its first class -/
noncomputable def discW (θ : Θ) (t : ℕ) (hs : Hist Θ) : ENNReal :=
  E.prior θ * p t * pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none else 1)

theorem genLex_S_disc_full (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) :
    (genLex E p G R).S (discSet p θ t hs ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      discW E p G θ t hs := by
  rw [genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl]
  have hsum : ∑' P, (discSet p θ t hs).indicator (fun P => discW E p G θ t hs *
      G.disclose t hs P.D) P = discW E p G θ t hs *
        ∑' P, (discSet p θ t hs).indicator (fun P => G.disclose t hs P.D) P := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  unfold discW at hsum ⊢
  rw [hsum]
  by_cases hpt : p t = 0
  · simp [hpt]
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · rw [tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD), PMF.tsum_coe, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t hs hne hpos]
    simp

theorem discW_ne_zero (θ : Θ) (t : ℕ) (hs : Hist Θ) (hN : (discSet p θ t hs).Nonempty) :
    discW E p G θ t hs ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
  · exact pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
      intro e he; simp [stopDevs] at he; rw [he.2])
  · have := stopF_ne_zero G t hs [] (by simp) (by simp)
    simpa using this

theorem disc_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (hs : Hist Θ) :
    Disjoint (discSet p θ t hs) (discSet p θ' t hs) :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)

/-- `IsInduced.odds_stop` -/
theorem genLex_odds_stop (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h) (discSet p θ t h)
      (discSet p θ' t h) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (discSet p θ t h ∪ discSet p θ' t h) ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t h ++ stopDevs G t h) ++ l ∧
        R.κ' P.t (prefDevs G t h ++ stopDevs G t h) = R.κ' t (prefDevs G t h ++ stopDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t h P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t h P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (disc_disjoint p hθ t h) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_disc_full E p G R hwf θ t h hne (by omega))
    (genLex_S_disc_full E p G R hwf θ' t h hne (by omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t h ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t h ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · unfold discW
    have hc := pathProb_cross (forced G (prefDevs G t h ++ stopDevs G t h))
      (forced G (prefDevs G t h)) θ θ' t h
    set F := (if h.length ≤ t then (forced G (prefDevs G t h ++ stopDevs G t h)).next t h none
      else 1)
    calc E.prior θ * p t * pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h * F * 1 *
          (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring

/-- `IsInduced.odds_disc` -/
theorem genLex_odds_disc (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    OddsCond (genLex E p G R).nu (discSet p θ t hs) (discSet p θ' t hs) (leafSet p θ t hs D)
      (leafSet p θ' t hs D) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  by_cases hok : hs ≠ [] ∧ hs.length ≤ t + 1
  swap
  · have h0 : ¬ ((discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p).Nonempty := by
      rintro ⟨P, hP | hP, hF⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
    unfold OddsCond
    rw [nu_of_empty E p G R _ _ h0, nu_of_empty E p G R _ _ h0]
    simp
  obtain ⟨hne, hlen⟩ := hok
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set s2 := s1 ++ discDevs G t hs D
  have hmin : ∀ P ∈ (discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p, ∃ l,
      devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t hs P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t hs P ⟨hP, hF⟩
  have hdevs : ∀ θ'' P, P ∈ leafSet p θ'' t hs D → devs G P = s2 := by
    intro θ'' P hP
    obtain ⟨-, -, ht, hhs, hD⟩ := hP
    unfold devs; rw [ht, hhs, hD]
  have hmin' : ∀ P ∈ (leafSet p θ t hs D ∪ leafSet p θ' t hs D) ∩ feasibleSet p, ∃ l,
      devs G P = s2 ++ l ∧ R.κ' P.t s2 = R.κ' t s2 := by
    rintro P ⟨hP | hP, hF⟩
    · exact ⟨[], by rw [hdevs θ P hP, List.append_nil], by rw [hP.2.2.1]⟩
    · exact ⟨[], by rw [hdevs θ' P hP, List.append_nil], by rw [hP.2.2.1]⟩
  have hleafS : ∀ θ'', (genLex E p G R).S (leafSet p θ'' t hs D ∩
      (genLex E p G R).cls (R.κ' t s2)) =
      ∑' P, (leafSet p θ'' t hs D).indicator (fun P => playLaw E p (forced G s2) P) P := by
    intro θ''
    rw [genLex_S_cls]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ leafSet p θ'' t hs D
    · have hc : P ∈ (genLex E p G R).cls (R.κ' t s2) :=
        ⟨hP.1, by show R.κ' P.t (devs G P) = _; rw [hdevs θ'' P hP, hP.2.2.1]⟩
      rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from ⟨hP, hc⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from fun h' => hP h'.1)]
  have hleafV : ∀ θ'' P, P ∈ leafSet p θ'' t hs D →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q =
        playLaw E p (forced G s2) P := by
    intro θ'' P hP
    have hsing : leafSet p θ'' t hs D = {P} := by
      have := leafSet_eq_singleton hP.1
      rw [hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2] at this
      exact this
    rw [hsing, tsum_eq_single P]
    · rw [Set.indicator_of_mem (Set.mem_singleton P)]
    · intro Q hQ
      rw [Set.indicator_of_notMem (by simpa using hQ)]
  have hleaf0 : ∀ θ'', (leafSet p θ'' t hs D) = ∅ →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q = 0 := by
    intro θ'' h0; rw [h0]; simp
  refine genLex_odds E p G R _ _ _ _ _ _ (disc_disjoint p hθ t hs)
    (Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)) t t _ _ hmin hmin'
    _ _ _ _ (genLex_S_disc_full E p G R hwf θ t hs hne hlen)
    (genLex_S_disc_full E p G R hwf θ' t hs hne hlen) (hleafS θ) (hleafS θ') ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t hs ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t hs ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, hF⟩
    · intro h0
      have := (add_eq_zero.1 h0).1
      rw [hleafV θ P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ P hP]; exact this)
    · intro h0
      have := (add_eq_zero.1 h0).2
      rw [hleafV θ' P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ' P hP]; exact this)
  · -- cross identity
    have hzero : ∀ θ₁ θ₂, (∃ P, P ∈ leafSet p θ₁ t hs D) → leafSet p θ₂ t hs D = ∅ →
        discW E p G θ₂ t hs = 0 := by
      intro θ₁ θ₂ ⟨P, hP⟩ h0
      unfold discW
      have : ∃ x ∈ hs, x.1 θ₂ x.2 = 0 := by
        by_contra hc
        push_neg at hc
        have hm : (⟨θ₂, t, hs, D⟩ : Play Θ) ∈ leafSet p θ₂ t hs D := by
          obtain ⟨hF, -, ht, hhs, hD⟩ := hP
          refine ⟨⟨ht ▸ hF.1, hne, by omega, hc, hhs ▸ hD ▸ hF.2.2.2.2⟩, rfl, rfl, rfl, rfl⟩
        rw [h0] at hm; exact hm
      rw [pathProb_eq_zero_of _ θ₂ t hs hne this]
      simp
    by_cases h1 : ∃ P, P ∈ leafSet p θ t hs D
    · by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · obtain ⟨P, hP⟩ := h1
        obtain ⟨P', hP'⟩ := h2
        rw [hleafV θ P hP, hleafV θ' P' hP',
          playLaw_at_disc E p G s2 θ t hs hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2.1,
          playLaw_at_disc E p G s2 θ' t hs hne hlen P' hP'.2.1 hP'.2.2.1 hP'.2.2.2.1,
          hP.2.2.2.2, hP'.2.2.2.2]
        unfold discW
        have hc := pathProb_cross (forced G s2) (forced G s1) θ θ' t hs
        set F2 := (if hs.length ≤ t then (forced G s2).next t hs none else 1)
        set F1 := (if hs.length ≤ t then (forced G s1).next t hs none else 1)
        set d := (forced G s2).disclose t hs D
        calc E.prior θ * p t * pathProb (forced G s2) θ t hs * F2 * d * 1 *
              (E.prior θ' * p t * pathProb (forced G s1) θ' t hs * F1)
            = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ t hs * pathProb (forced G s1) θ' t hs) := by ring
          _ = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ' t hs * pathProb (forced G s1) θ t hs) := by rw [hc]
          _ = _ := by ring
      · push_neg at h2
        have he : leafSet p θ' t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h2
        rw [hleaf0 θ' he, hzero θ θ' h1 he]
        simp
    · push_neg at h1
      have he : leafSet p θ t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h1
      rw [hleaf0 θ he]
      by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · rw [hzero θ' θ h2 he]; simp
      · push_neg at h2
        rw [hleaf0 θ' (Set.eq_empty_iff_forall_notMem.2 h2)]
        simp

/-- `IsInduced.odds_init` -/
theorem genLex_odds_init (hwf : WellFormed G) (θ θ' : Θ) (t t' : ℕ) (σ₀ : Experiment Θ)
    (s₀ : ℕ) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ' t' [])
      (nodeSet p θ t [(σ₀, s₀)]) (nodeSet p θ' t' [(σ₀, s₀)]) (σ₀ θ s₀) (σ₀ θ' s₀) := by
  by_cases hθt : θ = θ' ∧ t = t'
  · obtain ⟨rfl, rfl⟩ := hθt; exact oddsCond_self _ _ _ _
  have hdis : ∀ h h' : Hist Θ, Disjoint (nodeSet p θ t h) (nodeSet p θ' t' h') :=
    fun h h' => Set.disjoint_left.2 fun P hP hP' =>
      hθt ⟨hP.2.1.symm.trans hP'.2.1, hP.2.2.1.symm.trans hP'.2.2.1⟩
  set s1 := prefDevs G t [(σ₀, s₀)]
  have hs1 : prefDevs G t' [(σ₀, s₀)] = s1 := by simp only [s1, prefDevs_single]
  have hpos0 : ∀ e ∈ s1, e.1 = 0 := by
    intro e he; simp only [s1, prefDevs_single] at he; split_ifs at he <;> simp_all
  have hk1 : R.κ' t' s1 = R.κ' t s1 := R.share _ _ _ hpos0
  have hk0 : R.κ' t' [] = R.κ' t [] := R.share _ _ _ (by simp)
  have hmin' : ∀ P ∈ (nodeSet p θ t [(σ₀, s₀)] ∪ nodeSet p θ' t' [(σ₀, s₀)]) ∩ feasibleSet p,
      ∃ l, devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R (by simp) P ⟨hP, hF⟩
    · obtain ⟨l, hl, hk⟩ := node_hmin p G R (by simp) P ⟨hP, hF⟩
      rw [hs1] at hl hk
      exact ⟨l, hl, hk.trans hk1⟩
  have ha := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at ha
  have hb := genLex_S_root E p G R hwf t' (nodeSet p θ' t' []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf, hk0] at hb
  have ha' := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single] at ha'
  have hb' := genLex_S_node E p G R hwf (θ := θ') (t := t') (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single, hs1, hk1] at hb'
  refine genLex_odds E p G R _ _ _ _ _ _ (hdis _ _) (hdis _ _) t t _ _
    (root_hmin p G R _ t) hmin' _ _ _ _ ha hb ha' hb' ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => mul_ne_zero (E.prior_pos θ) (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).1
    · exact fun h0 => mul_ne_zero (E.prior_pos θ') (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single] at this
      exact this (add_eq_zero.1 h0).1
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single, hs1] at this
      exact this (add_eq_zero.1 h0).2
  · dsimp only
    ring

/-- the generic lexicographic CPS is induced by `G` -/
theorem genLex_isInduced (hwf : WellFormed G) : IsInduced E p G (genLex E p G R).nu where
  root := genLex_root E p G R hwf
  init := genLex_init E p G R hwf
  exp := fun θ t h σ s hne hlen hN => genLex_exp E p G R hwf θ t h σ s hne hlen hN
  stop := fun θ t h hne hlen hN => genLex_stop E p G R hwf θ t h hne hlen hN
  disc := genLex_disc E p G R hwf
  odds_init := genLex_odds_init E p G R hwf
  odds_exp := fun θ θ' t h σ s hne hlen => genLex_odds_exp E p G R hwf θ θ' t h σ s hne hlen
  odds_stop := fun θ θ' t h hne hlen => genLex_odds_stop E p G R hwf θ θ' t h hne hlen
  odds_disc := genLex_odds_disc E p G R hwf

/-- the default ranking: by the number of deviations, then by a well-order of signatures -/
noncomputable def defaultRank (Θ : Type u) : GenRank Θ (Lex (ℕ × Ordinal.{u})) where
  κ' _ s := toLex (s.length, Ordinal.typein (@WellOrderingRel (Sig Θ)) s)
  inj t t' s s' h := by
    have h2 := congrArg (fun x => (ofLex x).2) h
    simp only [ofLex_toLex] at h2
    exact (Function.Embedding.apply_eq_iff_eq
      (Ordinal.typein (@WellOrderingRel (Sig Θ))).toEmbedding s s').mp h2
  mono t s l hl := by
    rw [Prod.Lex.toLex_lt_toLex]
    left
    simp only [List.length_append]
    have : 0 < l.length := List.length_pos_iff.2 hl
    omega
  share _ _ _ _ := rfl

/-- every well-formed sender strategy induces an all-set CPS -/
theorem exists_induced (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (hwf : WellFormed G) : ∃ ν : ConditionalLaw (Play Θ), IsCPS p ν ∧ IsInduced E p G ν :=
  ⟨(genLex E p G (defaultRank Θ)).nu, (genLex E p G (defaultRank Θ)).isCPS,
    genLex_isInduced E p G (defaultRank Θ) hwf⟩

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 9: the class weight of a play factors as
`prior(θ) · p(t) · likelihood(θ, history) · F(t, history, D)` with `F` independent of the state.
Consequently the weight of a receiver information set within a class is a mixture of naive
likelihood profiles. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the likelihood of the outcomes of a history in state `θ` -/
noncomputable def lik (θ : Θ) (h : Hist Θ) : ENNReal := (h.map fun x => x.1 θ x.2).prod

/-- the strategy probabilities along `ys` after `pre` -/
noncomputable def stratStep (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * stratStep G t (pre ++ [y]) ys

/-- the strategy probabilities along a history -/
noncomputable def stratPath (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * stratStep G t [x0] r

theorem stepProb_eq (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys = lik θ ys * stratStep G t pre ys := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb, stratStep, lik]
  | cons y ys ih =>
    intro pre
    simp only [stepProb, stratStep, ih, lik, List.map_cons, List.prod_cons]
    ring

theorem pathProb_eq (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h = lik θ h * stratPath G t h := by
  cases h with
  | nil => simp [pathProb, stratPath, lik]
  | cons x0 r =>
    simp only [pathProb, stratPath, stepProb_eq, lik, List.map_cons, List.prod_cons]
    ring

/-- the state-free factor of a play's weight -/
noncomputable def stratF (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : ENNReal :=
  stratPath G t hs * (if hs.length ≤ t then G.next t hs none else 1) * G.disclose t hs D

theorem playLaw_factor (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (P : Play Θ)
    (hP : P ∈ feasibleSet p) :
    playLaw E p G P = E.prior P.θ * p P.t * lik P.θ P.hs * stratF G P.t P.hs P.D := by
  rw [playLaw_node E p G P.θ P.t P.hs hP.2.1 hP.2.2.1 P rfl rfl (List.prefix_refl _),
    pathProb_eq, stratF]
  split_ifs with hl
  · rw [nodeLaw_stop G P.θ P.t P.hs hl P rfl rfl rfl]; ring
  · rw [nodeLaw_full G P.θ P.t P.hs (by have := hP.2.2.1; omega) P rfl rfl rfl]; ring

/-- the deviation signature, as a function of the state-free coordinates -/
noncomputable def devsQ (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  prefDevs G t hs ++ stopDevs G t hs ++ discDevs G t hs D

theorem devs_eq (G : SenderStrategy Θ) (P : Play Θ) : devs G P = devsQ G P.t P.hs P.D := rfl

/-- the state-free factor of a play's class weight -/
noncomputable def Fd (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : ENNReal :=
  stratF (forced G (devsQ G t hs D)) t hs D

/-- the state-free part of feasibility -/
def Feas0 (p : PMF ℕ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Prop :=
  p t ≠ 0 ∧ hs ≠ [] ∧ hs.length ≤ t + 1 ∧ D ⊆ Finset.Icc 1 (hs.length - 1)

theorem lik_eq_zero {θ : Θ} {hs : Hist Θ} (h : ¬ ∀ x ∈ hs, x.1 θ x.2 ≠ 0) : lik θ hs = 0 := by
  push_neg at h
  obtain ⟨x, hx, h0⟩ := h
  unfold lik
  rw [List.prod_eq_zero_iff]
  exact List.mem_map.2 ⟨x, hx, h0⟩

/-- sums over plays in a fixed state -/
theorem tsum_play_theta (f : Play Θ → ENNReal) (θ : Θ) :
    ∑' P, {P : Play Θ | P.θ = θ}.indicator f P =
      ∑' q : ℕ × Hist Θ × Finset ℕ, f ⟨θ, q.1, q.2.1, q.2.2⟩ := by
  let e : Play Θ ≃ Θ × (ℕ × Hist Θ × Finset ℕ) :=
    ⟨fun P => (P.θ, P.t, P.hs, P.D), fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩,
      fun P => rfl, fun q => rfl⟩
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  rw [tsum_eq_single θ]
  · refine tsum_congr fun q => ?_
    rw [Set.indicator_of_mem (show e.symm (θ, q) ∈ {P : Play Θ | P.θ = θ} from rfl)]; rfl
  · intro a ha
    refine ENNReal.tsum_eq_zero.2 fun q => ?_
    rw [Set.indicator_of_notMem]
    exact ha

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- **Class weights factor through likelihood profiles.** For a set `X` whose membership (among
plays with outcomes possible in state `θ`) is described by a state-free condition `T`, the weight
of `X ∩ {state θ}` within class `k` is `prior(θ)` times a mixture of the likelihoods `lik θ hs`,
with state-free coefficients. -/
theorem genLex_S_theta (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) (X : Set (Play Θ)) (T : Set (ℕ × Hist Θ × Finset ℕ)) (θ : Θ) (k : K)
    (hX : ∀ q : ℕ × Hist Θ × Finset ℕ, (∀ x ∈ q.2.1, x.1 θ x.2 ≠ 0) →
      ((⟨θ, q.1, q.2.1, q.2.2⟩ : Play Θ) ∈ X ↔ q ∈ T)) :
    (genLex E p G R).S (X ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls k) =
      E.prior θ * ∑' q : ℕ × Hist Θ × Finset ℕ,
        {q : ℕ × Hist Θ × Finset ℕ | q ∈ T ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
            R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = k}.indicator
          (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q := by
  unfold LexData.S
  have h1 : ∀ P, (X ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls k).indicator (genLex E p G R).w P =
      {P : Play Θ | P.θ = θ}.indicator
        (fun P => (X ∩ (genLex E p G R).cls k).indicator (genLex E p G R).w P) P := by
    intro P
    by_cases hθ : P.θ = θ
    · rw [Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ} from hθ)]
      by_cases hm : P ∈ X ∩ (genLex E p G R).cls k
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_inter (Set.mem_inter hm.1 hθ) hm.2)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem]
        exact fun h => hm ⟨h.1.1, h.2⟩
    · rw [Set.indicator_of_notMem (show P ∉ {P : Play Θ | P.θ = θ} from hθ),
        Set.indicator_of_notMem]
      exact fun h => hθ h.1.2
  rw [tsum_congr h1, tsum_play_theta, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  obtain ⟨t, hs, D⟩ := q
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · have hXq := hX (t, hs, D) hpos
    by_cases hm : (⟨θ, t, hs, D⟩ : Play Θ) ∈ X ∩ (genLex E p G R).cls k
    · rw [Set.indicator_of_mem hm]
      have hF : (⟨θ, t, hs, D⟩ : Play Θ) ∈ feasibleSet p := hm.2.1
      have hk := hm.2.2
      rw [Set.indicator_of_mem]
      · show playLaw E p (forced G (devs G _)) _ = _
        rw [playLaw_factor E p _ _ hF]
        simp only [Fd, devs_eq]; ring
      · exact ⟨hXq.1 hm.1, ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hk⟩
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem, mul_zero]
      rintro ⟨hT, hf, hk⟩
      exact hm ⟨hXq.2 hT, ⟨hf.1, hf.2.1, hf.2.2.1, hpos, hf.2.2.2⟩, hk⟩
  · rw [Set.indicator_of_notMem (fun hm => hpos hm.2.1.2.2.2.1)]
    by_cases hq : (t, hs, D) ∈ {q : ℕ × Hist Θ × Finset ℕ | q ∈ T ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = k}
    · rw [Set.indicator_of_mem hq]; simp [lik_eq_zero hpos]
    · rw [Set.indicator_of_notMem hq, mul_zero]

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 10: receiver beliefs from class weights. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


namespace SelectiveDisclosure

namespace InfraR

open Infra

open Play

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- the weight of a set within a class splits over the states -/
theorem LexData.S_split_theta {p : PMF ℕ} (L : LexData Θ K p) (X : Set (Play Θ)) :
    L.S X = ∑ θ, L.S (X ∩ {P | P.θ = θ}) := by
  unfold LexData.S
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun P => ?_
  rw [Finset.sum_eq_single P.θ]
  · by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ X ∩ {P_1 : Play Θ | P_1.θ = P.θ} from ⟨hP, rfl⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (fun h => hP h.1)]
  · intro θ _ hθ
    exact Set.indicator_of_notMem (fun h => hθ h.2.symm) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Receiver beliefs in a lexicographic CPS.** If the first class meeting the receiver set
`h` is `k` and its weight in state `θ` is `prior θ * W θ`, the belief is the normalized
`prior θ * W θ`. -/
theorem LexData.recvBelief_eq {p : PMF ℕ} (L : LexData Θ K p) (prior : Θ → ENNReal) (h : Hist Θ)
    (k : K) (hk : ∃ P ∈ recvInfo p h, L.κ P = k) (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P)
    (W : Θ → ENNReal)
    (hW : ∀ θ, L.S (recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k) = prior θ * W θ) (θ : Θ) :
    recvBelief L.nu p h θ = ((prior θ * W θ) / ∑ θ', prior θ' * W θ').toReal := by
  have hsub : recvInfo p h ∩ feasibleSet p = recvInfo p h :=
    Set.inter_eq_left.2 fun P hP => hP.1
  obtain ⟨P0, hP0, hP0k⟩ := hk
  have hB : (recvInfo p h ∩ feasibleSet p).Nonempty := ⟨P0, hP0, hP0.1⟩
  unfold recvBelief
  rw [L.nu_eq _ _ hB, L.key_eq _ hB k ⟨P0, ⟨hP0, hP0.1⟩, hP0k⟩ (fun P hP => hmin P hP.1),
    hW θ, InfraR.LexData.S_split_theta L (recvInfo p h ∩ L.cls k)]
  congr 2
  refine Finset.sum_congr rfl fun θ' _ => ?_
  rw [← hW θ']
  congr 1
  ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

theorem lik_toReal (θ : Θ) (h : Hist Θ) :
    (lik θ h).toReal = (h.map fun x => ((x.1 θ) x.2).toReal).prod := by
  induction h with
  | nil => simp [lik]
  | cons x r ih =>
    simp only [lik, List.map_cons, List.prod_cons, ENNReal.toReal_mul] at ih ⊢
    rw [ih]

theorem lik_ne_top (θ : Θ) (h : Hist Θ) : lik θ h ≠ ⊤ := by
  induction h with
  | nil => simp [lik]
  | cons x r ih =>
    simp only [lik, List.map_cons, List.prod_cons] at ih ⊢
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) ih

/-- **Naive receiver beliefs.** If the first class meeting `h` has weight
`prior θ * (lik θ H * c)` in state `θ` (a common positive finite factor `c`), the receiver's belief
at `h` is the naive belief from the history `H`. -/
theorem LexData.recvBelief_naive (E : Environment Θ A) {p : PMF ℕ} (L : LexData Θ K p)
    (h : Hist Θ) (k : K) (hk : ∃ P ∈ recvInfo p h, L.κ P = k)
    (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P) (H : Hist Θ) (c : ENNReal) (hc0 : c ≠ 0)
    (hct : c ≠ ⊤)
    (hW : ∀ θ, L.S (recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k) = E.prior θ * (lik θ H * c))
    (θ : Θ) : recvBelief L.nu p h θ = naiveBelief E H θ := by
  rw [InfraR.LexData.recvBelief_eq L E.prior h k hk hmin _ hW θ]
  have hfin : ∀ θ, E.prior θ * lik θ H ≠ ⊤ := fun θ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (lik_ne_top θ H)
  have h1 : ∀ θ, E.prior θ * (lik θ H * c) = E.prior θ * lik θ H * c := fun θ => by ring
  simp only [h1]
  rw [← Finset.sum_mul, ENNReal.mul_div_mul_right _ _ hc0 hct, ENNReal.toReal_div,
    ENNReal.toReal_sum (fun θ _ => hfin θ)]
  unfold naiveBelief naiveLik
  simp only [ENNReal.toReal_mul, lik_toReal, Environment.π0]

end InfraR

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 1: path factorization of the play law and deviation
signatures. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- a sender action at a position of the play -/
inductive SAct (Θ : Type*) where
  | exp (σ : Experiment Θ)
  | stop
  | disc (D : Finset ℕ)

/-- a deviation signature: positions and actions that have probability zero -/
abbrev Sig (Θ : Type*) := List (ℕ × SAct Θ)

/-- product of the step probabilities along `ys` after the history `pre` -/
noncomputable def stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys

/-- the probability of the sender history `h` (initial pair first) -/
noncomputable def pathProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r

theorem addRun_factor (G : SenderStrategy Θ) (θ : Θ) (t m : ℕ) :
    ∀ (ys pre hs : Hist Θ), pre ++ ys <+: hs →
      G.addRun θ t (m + ys.length) pre hs =
        stepProb G θ t pre ys * G.addRun θ t m (pre ++ ys) hs := by
  intro ys
  induction ys with
  | nil => intro pre hs _; simp [stepProb]
  | cons y ys ih =>
    intro pre hs hpre
    have hpre' : pre ++ [y] ++ ys <+: hs := by simpa using hpre
    have h1 : m + (y :: ys).length = (m + ys.length) + 1 := by simp; omega
    rw [h1, addRun_step G θ t (m + ys.length) pre hs y
      ((List.prefix_append (pre ++ [y]) ys).trans hpre'), ih (pre ++ [y]) hs hpre']
    simp only [stepProb, List.append_assoc, List.singleton_append]
    ring

theorem playLaw_node (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs) :
    playLaw E p G P = E.prior θ * p t * pathProb G θ t h * nodeLaw G θ t h P := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨zs, hz⟩ := hpre
  rw [playLaw_apply, nodeLaw_apply G θ t _ P hθ ht, ← hz, List.cons_append, fullHistLaw_cons, hθ, ht]
  have hl : t = (t + 1 - (x0 :: r).length) + r.length := by simp at hlen ⊢; omega
  rw [show (x0 :: (r ++ zs)) = [x0] ++ r ++ zs by simp]
  have hA := addRun_factor G θ t (t + 1 - (x0 :: r).length) r [x0] ([x0] ++ r ++ zs)
    (List.prefix_append _ _)
  rw [← hl] at hA
  rw [hA]
  simp only [pathProb, List.singleton_append]
  ring

theorem nodeLaw_child (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (x : Experiment Θ × ℕ) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hpre : h ++ [x] <+: P.hs) :
    nodeLaw G θ t h P = G.next t h (some x.1) * x.1 θ x.2 * nodeLaw G θ t (h ++ [x]) P := by
  rw [nodeLaw_apply G θ t _ P hθ ht, nodeLaw_apply G θ t _ P hθ ht]
  have : t + 1 - h.length = (t + 1 - (h ++ [x]).length) + 1 := by simp; omega
  rw [this, addRun_step G θ t _ h P.hs x hpre]
  ring

theorem nodeLaw_stop (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.next t h none * G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP]
  have : t + 1 - h.length = (t - h.length) + 1 := by omega
  rw [this, addRun_self]

theorem nodeLaw_full (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length = t + 1)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP, hlen, Nat.sub_self]
  simp [SenderStrategy.addRun]

/-- two strategies agreeing on all histories extending `h` (from length `h.length` on) have the
same continuation law -/
theorem addRun_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (n : ℕ)
    (hnext : ∀ h' : Hist Θ, n ≤ h'.length → G.next t h' = G'.next t h') :
    ∀ (m : ℕ) (h : Hist Θ), n ≤ h.length → G.addRun θ t m h = G'.addRun θ t m h := by
  intro m
  induction m with
  | zero => intro h _; rfl
  | succ m ih =>
    intro h hh
    simp only [SenderStrategy.addRun]
    rw [hnext h hh]
    congr 1
    funext o
    cases o with
    | none => rfl
    | some σ =>
      simp only
      congr 1
      funext s
      exact ih _ (by simp; omega)

theorem nodeLaw_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hnext : ∀ h' : Hist Θ, h.length ≤ h'.length → G.next t h' = G'.next t h')
    (hdisc : ∀ h' : Hist Θ, h.length ≤ h'.length → G.disclose t h' = G'.disclose t h') :
    nodeLaw G θ t h = nodeLaw G' θ t h := by
  unfold nodeLaw
  rw [addRun_congr G G' θ t h.length hnext _ h le_rfl]
  ext P
  simp only [PMF.bind_apply]
  refine tsum_congr fun hs => ?_
  by_cases hq : G'.addRun θ t (t + 1 - h.length) h hs = 0
  · simp [hq]
  · rw [hdisc hs (addRun_support G' θ t _ h hs hq).1.length_le]

/-! ### Deviation signatures -/

/-- deviations among the additional experiments `ys` run after `pre` -/
noncomputable def expDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → Sig Θ
  | _, [] => []
  | pre, y :: ys => (if G.next t pre (some y.1) = 0 then [(pre.length, SAct.exp y.1)] else []) ++
      expDevs G t (pre ++ [y]) ys

/-- deviations among the experiments of the sender history `h` -/
noncomputable def prefDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Sig Θ
  | [] => []
  | x0 :: r => (if G.init x0.1 = 0 then [(0, SAct.exp x0.1)] else []) ++ expDevs G t [x0] r

/-- a stopping deviation -/
noncomputable def stopDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) : Sig Θ :=
  if hs.length ≤ t ∧ G.next t hs none = 0 then [(hs.length, SAct.stop)] else []

/-- a disclosure deviation -/
noncomputable def discDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  if G.disclose t hs D = 0 then [(hs.length, SAct.disc D)] else []

/-- the deviation signature of a play -/
noncomputable def devs (G : SenderStrategy Θ) (P : Play Θ) : Sig Θ :=
  prefDevs G P.t P.hs ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D

theorem expDevs_append (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre zs : Hist Θ),
      expDevs G t pre (ys ++ zs) = expDevs G t pre ys ++ expDevs G t (pre ++ ys) zs := by
  intro ys
  induction ys with
  | nil => intro pre zs; simp [expDevs]
  | cons y ys ih =>
    intro pre zs
    simp only [List.cons_append, expDevs, ih, List.append_assoc, List.singleton_append, List.nil_append]

theorem prefDevs_append (G : SenderStrategy Θ) (t : ℕ) (h zs : Hist Θ) (hne : h ≠ []) :
    prefDevs G t (h ++ zs) = prefDevs G t h ++ expDevs G t h zs := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, prefDevs, expDevs_append, List.append_assoc, List.singleton_append, List.nil_append]

theorem expDevs_nil_of_stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≠ 0 → expDevs G t pre ys = [] := by
  intro ys
  induction ys with
  | nil => intro pre _; rfl
  | cons y ys ih =>
    intro pre hne
    simp only [stepProb, ne_eq, mul_eq_zero, not_or] at hne
    simp only [expDevs, hne.1.1, if_false, List.nil_append]
    exact ih _ hne.2

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 2: the forced strategy of a deviation signature. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

open Classical in
/-- the strategy that plays the deviations of `s` at their positions and follows `G` elsewhere -/
noncomputable def forced (G : SenderStrategy Θ) (s : Sig Θ) : SenderStrategy Θ where
  init := if hx : ∃ σ, (0, SAct.exp σ) ∈ s then PMF.pure hx.choose else G.init
  next t h := if hx : ∃ σ, (h.length, SAct.exp σ) ∈ s then PMF.pure (some hx.choose)
    else if (h.length, SAct.stop) ∈ s then PMF.pure none else G.next t h
  disclose t hs := if hx : ∃ D, (hs.length, SAct.disc D) ∈ s then PMF.pure hx.choose
    else G.disclose t hs

theorem forced_init_of (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 ≠ 0) :
    (forced G s).init = G.init := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨σ, hσ⟩
  exact hs _ hσ rfl

theorem forced_init_exp (G : SenderStrategy Θ) (s : Sig Θ) (σ : Experiment Θ)
    (hmem : (0, SAct.exp σ) ∈ s) (huniq : ∀ e ∈ s, e.1 = 0 → e = (0, SAct.exp σ)) :
    (forced G s).init = PMF.pure σ := by
  simp only [forced]
  have hx : ∃ σ', (0, SAct.exp σ') ∈ s := ⟨σ, hmem⟩
  rw [dif_pos hx]
  have := huniq _ hx.choose_spec rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this]

theorem forced_next_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hs : ∀ e ∈ s, e.1 ≠ h.length) : (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg]
  · intro hm; exact hs _ hm rfl
  · rintro ⟨σ, hσ⟩; exact hs _ hσ rfl

theorem forced_next_exp (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (σ : Experiment Θ) (hmem : (h.length, SAct.exp σ) ∈ s)
    (huniq : ∀ e ∈ s, e.1 = h.length → e = (h.length, SAct.exp σ)) :
    (forced G s).next t h = PMF.pure (some σ) := by
  simp only [forced]
  have hx : ∃ σ', (h.length, SAct.exp σ') ∈ s := ⟨σ, hmem⟩
  rw [dif_pos hx]
  have := huniq _ hx.choose_spec rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this]

theorem forced_next_stop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hmem : (h.length, SAct.stop) ∈ s) (hnoexp : ∀ σ, (h.length, SAct.exp σ) ∉ s) :
    (forced G s).next t h = PMF.pure none := by
  simp only [forced]
  rw [dif_neg, if_pos hmem]
  rintro ⟨σ, hσ⟩; exact hnoexp σ hσ

theorem forced_next_nostop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hstop : (h.length, SAct.stop) ∉ s) (hnoexp : ∀ σ, (h.length, SAct.exp σ) ∉ s) :
    (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg hstop]
  rintro ⟨σ, hσ⟩; exact hnoexp σ hσ

theorem forced_disc_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ)
    (hno : ∀ D, (hs.length, SAct.disc D) ∉ s) : (forced G s).disclose t hs = G.disclose t hs := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨D, hD⟩; exact hno D hD

theorem forced_disc_dev (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hmem : (hs.length, SAct.disc D) ∈ s)
    (huniq : ∀ D', (hs.length, SAct.disc D') ∈ s → D' = D) :
    (forced G s).disclose t hs = PMF.pure D := by
  simp only [forced]
  have hx : ∃ D', (hs.length, SAct.disc D') ∈ s := ⟨D, hmem⟩
  rw [dif_pos hx, huniq _ hx.choose_spec]

/-! ### Positions -/

theorem expDevs_pos (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), ∀ e ∈ expDevs G t pre ys,
      pre.length ≤ e.1 ∧ e.1 < pre.length + ys.length := by
  intro ys
  induction ys with
  | nil => intro pre e he; simp [expDevs] at he
  | cons y ys ih =>
    intro pre e he
    simp only [expDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he with h0
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := ih _ e he
      simp at this ⊢; omega

theorem prefDevs_pos (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) :
    ∀ e ∈ prefDevs G t h, e.1 < h.length := by
  intro e he
  cases h with
  | nil => simp [prefDevs] at he
  | cons x0 r =>
    simp only [prefDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := expDevs_pos G t r [x0] e he
      simp at this ⊢; omega

theorem prefDevs_snoc (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    prefDevs G t (h ++ [y]) = prefDevs G t h ++
      (if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1)] else []) := by
  rw [prefDevs_append G t h [y] hne]
  simp [expDevs]

/-! ### Path probabilities -/

theorem stepProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ) (y : Experiment Θ × ℕ),
      stepProb G θ t pre (ys ++ [y]) =
        stepProb G θ t pre ys * G.next t (pre ++ ys) (some y.1) * y.1 θ y.2 := by
  intro ys
  induction ys with
  | nil => intro pre y; simp [stepProb]
  | cons z ys ih =>
    intro pre y
    simp only [List.cons_append, stepProb, ih, List.append_assoc, List.singleton_append,
      List.nil_append]
    ring

theorem pathProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    pathProb G θ t (h ++ [y]) = pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, pathProb, stepProb_append, List.singleton_append, List.nil_append]
  ring

theorem stepProb_congr (G G' : SenderStrategy Θ) (θ : Θ) (t n : ℕ) :
    ∀ (ys pre : Hist Θ), pre.length + ys.length ≤ n →
      (∀ h' : Hist Θ, h'.length < n → G.next t h' = G'.next t h') →
      stepProb G θ t pre ys = stepProb G' θ t pre ys := by
  intro ys
  induction ys with
  | nil => intro pre _ _; rfl
  | cons y ys ih =>
    intro pre hl hnext
    simp only [stepProb]
    rw [hnext pre (by simp at hl; omega), ih _ (by simp at hl ⊢; omega) hnext]

theorem pathProb_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hinit : G.init = G'.init)
    (hnext : ∀ h' : Hist Θ, h'.length < h.length → G.next t h' = G'.next t h') :
    pathProb G θ t h = pathProb G' θ t h := by
  cases h with
  | nil => rfl
  | cons x0 r =>
    simp only [pathProb, hinit]
    rw [stepProb_congr G G' θ t (x0 :: r).length r [x0] (by simp; omega) hnext]

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 3: positivity and support of the forced play laws. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem pathProb_forced_ne_zero (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ l : Sig Θ, (∀ e ∈ l, h.length ≤ e.1) →
      pathProb (forced G (prefDevs G t h ++ l)) θ t h ≠ 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ hpos l hl
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb, stepProb, mul_one]
      have hy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
      refine mul_ne_zero ?_ hy
      simp only [List.nil_append, List.length_singleton] at hl
      by_cases h0 : G.init y.1 = 0
      · have hpd : prefDevs G t [y] = [(0, SAct.exp y.1)] := by simp [prefDevs, expDevs, h0]
        rw [hpd, forced_init_exp G _ y.1 (by simp)]
        · simp
        · intro e he he0
          simp only [List.singleton_append, List.mem_cons] at he
          rcases he with he | he
          · exact he
          · have := hl e he; omega
      · have hpd : prefDevs G t [y] = [] := by simp [prefDevs, expDevs, h0]
        rw [hpd, List.nil_append, forced_init_of G l (fun e he => by have := hl e he; omega)]
        exact h0
    · rw [pathProb_append _ θ t h hh y]
      have hpd := prefDevs_snoc G t h hh y
      set B : Sig Θ := if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1)] else [] with hB
      rw [hpd, List.append_assoc]
      have hBl : ∀ e ∈ B ++ l, h.length ≤ e.1 := by
        intro e he
        rcases List.mem_append.1 he with he | he
        · rw [hB] at he; split_ifs at he
          · simp only [List.mem_singleton] at he; subst he; exact le_rfl
          · simp at he
        · have := hl e he; simp at this; omega
      refine mul_ne_zero (mul_ne_zero (ih hh (fun x hx => hpos x (by simp [hx])) _ hBl) ?_)
        (hpos y (by simp))
      have hpre := prefDevs_pos G t h
      by_cases hg : G.next t h (some y.1) = 0
      · have hBe : B = [(h.length, SAct.exp y.1)] := by rw [hB, if_pos hg]
        rw [forced_next_exp G _ t h y.1 (by rw [hBe]; simp)]
        · simp
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe] at he
            rcases List.mem_append.1 he with he | he
            · simpa using he
            · have := hl e he; simp at this; omega
      · have hBe : B = [] := by rw [hB, if_neg hg]
        rw [forced_next_of G _ t h]
        · exact hg
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe, List.nil_append] at he
            have := hl e he; simp at this; omega

theorem devs_pos_ge (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    ∀ e ∈ stopDevs G t hs ++ discDevs G t hs D, e.1 = hs.length := by
  intro e he
  simp only [stopDevs, discDevs, List.mem_append] at he
  rcases he with he | he <;> split_ifs at he <;> simp_all

/-- the forced law of a feasible play's own signature charges it -/
theorem playLaw_forced_ne_zero (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (P : Play Θ) (hP : Feasible p P) : playLaw E p (forced G (devs G P)) P ≠ 0 := by
  obtain ⟨hpt, hne, hlen, hpos, hD⟩ := hP
  set s := devs G P with hs
  have hs' : s = prefDevs G P.t P.hs ++ (stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D) := by
    rw [hs, devs, List.append_assoc]
  rw [playLaw_node E p _ P.θ P.t P.hs hne hlen P rfl rfl (List.prefix_refl _)]
  have hpre := prefDevs_pos G P.t P.hs
  have hl := devs_pos_ge G P.t P.hs P.D
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos _) hpt) ?_) ?_
  · rw [hs']
    exact pathProb_forced_ne_zero G P.θ P.t P.hs hne hpos _ (fun e he => (hl e he).ge)
  · -- disclosure factor
    have hdisc : (forced G s).disclose P.t P.hs P.D ≠ 0 := by
      by_cases hd : G.disclose P.t P.hs P.D = 0
      · rw [forced_disc_dev G s P.t P.hs P.D]
        · simp
        · rw [hs']; simp [discDevs, hd]
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs] at h1; exact h1.2
      · rw [forced_disc_of]
        · exact hd
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs, hd] at h1
    rcases Nat.lt_or_ge P.hs.length (P.t + 1) with hlt | hge
    · rw [nodeLaw_stop _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      refine mul_ne_zero ?_ hdisc
      have hnoexp : ∀ σ, (P.hs.length, SAct.exp σ) ∉ s := by
        intro σ hσ
        rw [hs'] at hσ
        simp only [List.mem_append] at hσ
        rcases hσ with h1 | h1 | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs] at h1
        · simp [discDevs] at h1
      by_cases hn : G.next P.t P.hs none = 0
      · rw [forced_next_stop G s P.t P.hs ?_ hnoexp]
        · simp
        · rw [hs']; simp [stopDevs, hn]; omega
      · rw [forced_next_nostop G s P.t P.hs ?_ hnoexp]
        · exact hn
        · intro h1
          rw [hs'] at h1
          simp only [List.mem_append] at h1
          rcases h1 with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs, hn] at h1
          · simp [discDevs] at h1
    · rw [nodeLaw_full _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      exact hdisc

/-- the forced law of a node's prefix signature agrees with `G` after the node -/
theorem nodeLaw_forced_prefix (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeLaw (forced G (prefDevs G t h)) θ t h = nodeLaw G θ t h := by
  have hpre := prefDevs_pos G t h
  apply nodeLaw_congr
  · intro h' hh'
    exact forced_next_of G _ t h' (fun e he he' => by have := hpre e he; omega)
  · intro h' hh'
    exact forced_disc_of G _ t h' (fun D hD => by have := hpre _ hD; simp at this; omega)

/-- support: a play through the node `(θ, t, h)` charged by the forced law of `h`'s prefix
signature follows `G` after `h` -/
theorem devs_of_support (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs)
    (hPL : playLaw E p (forced G (prefDevs G t h)) P ≠ 0) : devs G P = prefDevs G t h := by
  rw [playLaw_node E p _ θ t h hne hlen P hθ ht hpre, nodeLaw_forced_prefix] at hPL
  have hN : nodeLaw G θ t h P ≠ 0 := fun h0 => hPL (by rw [h0, mul_zero])
  rw [nodeLaw_apply G θ t h P hθ ht] at hN
  have hA : G.addRun θ t (t + 1 - h.length) h P.hs ≠ 0 := fun h0 => hN (by rw [h0, zero_mul])
  have hDd : G.disclose t P.hs P.D ≠ 0 := fun h0 => hN (by rw [h0, mul_zero])
  obtain ⟨ys, hys⟩ := hpre
  have hsupp := addRun_support G θ t _ h P.hs hA
  rw [← hys] at hsupp hA
  simp only [List.length_append] at hsupp
  have hm : t + 1 - h.length = (t + 1 - h.length - ys.length) + ys.length := by omega
  rw [hm, addRun_factor G θ t _ ys h _ (List.prefix_refl _)] at hA
  have hstep : stepProb G θ t h ys ≠ 0 := fun h0 => hA (by rw [h0, zero_mul])
  have hrest : G.addRun θ t (t + 1 - h.length - ys.length) (h ++ ys) (h ++ ys) ≠ 0 :=
    fun h0 => hA (by rw [h0, mul_zero])
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne, expDevs_nil_of_stepProb G θ t ys h hstep]
  have hstop : stopDevs G t (h ++ ys) = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨hl, hz⟩
    have : t + 1 - h.length - ys.length = (t - h.length - ys.length) + 1 := by
      simp at hl; omega
    rw [this, addRun_self] at hrest
    exact hrest hz
  have hdisc : discDevs G t (h ++ ys) P.D = [] := by
    unfold discDevs; rw [if_neg]; rw [hys]; exact hDd
  rw [hstop, hdisc]
  simp

/-- support for disclosure nodes -/
theorem devs_of_support_disc (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ)
    (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hP : P.hs = hs)
    (hPL : playLaw E p (forced G (prefDevs G t hs ++ stopDevs G t hs)) P ≠ 0) :
    devs G P = prefDevs G t hs ++ stopDevs G t hs := by
  have hpre := prefDevs_pos G t hs
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])] at hPL
  have hN : nodeLaw (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs P ≠ 0 :=
    fun h0 => hPL (by rw [h0, mul_zero])
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs =
      G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  have hDd : G.disclose t hs P.D ≠ 0 := by
    rcases Nat.lt_or_ge hs.length (t + 1) with hlt | hge
    · rw [nodeLaw_stop _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact fun h0 => hN (by rw [h0, mul_zero])
    · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact hN
  unfold devs
  rw [ht, hP]
  have : discDevs G t hs P.D = [] := by unfold discDevs; rw [if_neg hDd]
  rw [this, List.append_nil]

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 4: the lexicographic data of a ranked signature system and the
weights of node sets. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- a ranking of deviation signatures (with the sender's type) into a well-order -/
structure GenRank (Θ : Type*) (K : Type*) [LinearOrder K] where
  κ' : ℕ → Sig Θ → K
  inj : ∀ t t' s s', κ' t s = κ' t' s' → s = s'
  mono : ∀ t s l, l ≠ [] → κ' t s < κ' t (s ++ l)
  share : ∀ t t' s, (∀ e ∈ s, e.1 = 0) → κ' t s = κ' t' s

/-- disclosure choices lie in `{1, …, k − 1}` -/
def WellFormed (G : SenderStrategy Θ) : Prop :=
  ∀ t hs D, G.disclose t hs D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- the lexicographic data of a ranked signature system -/
noncomputable def genLex (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) : LexData Θ K p where
  κ P := R.κ' P.t (devs G P)
  w P := playLaw E p (forced G (devs G P)) P
  pos P hP := playLaw_forced_ne_zero E p G P hP
  fin k := by
    by_cases hk : ∃ P0, P0 ∈ feasibleSet p ∧ R.κ' P0.t (devs G P0) = k
    · obtain ⟨P0, -, hP0⟩ := hk
      refine ne_top_of_le_ne_top (b := ∑' P, playLaw E p (forced G (devs G P0)) P) ?_ ?_
      · rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
      · refine ENNReal.tsum_le_tsum fun P => ?_
        by_cases hP : P ∈ {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}
        · rw [Set.indicator_of_mem hP]
          have := R.inj _ _ _ _ (hP.2.trans hP0.symm)
          rw [this]
        · rw [Set.indicator_of_notMem hP]; exact bot_le
    · have : ∀ P, ({P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}).indicator
          (fun P => playLaw E p (forced G (devs G P)) P) P = 0 := by
        intro P
        exact Set.indicator_of_notMem (s := {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k})
          (fun hP => hk ⟨P, hP⟩) _
      simp only [this, tsum_zero]; exact ENNReal.zero_ne_top

variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem genLex_S_cls (X : Set (Play Θ)) (t : ℕ) (s : Sig Θ) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) =
      ∑' P, (X ∩ (genLex E p G R).cls (R.κ' t s)).indicator
        (fun P => playLaw E p (forced G s) P) P := by
  unfold LexData.S
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ X ∩ (genLex E p G R).cls (R.κ' t s)
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    have := R.inj _ _ _ _ hP.2.2
    simp only [genLex, this]
  · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP]

theorem mem_cls_iff (k : K) (P : Play Θ) :
    P ∈ (genLex E p G R).cls k ↔ P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k := Iff.rfl

theorem pathProb_eq_zero_of (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∃ x ∈ h, x.1 θ x.2 = 0) → pathProb G θ t h = 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ ⟨x, hx, hx0⟩
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      simp [pathProb, stepProb, hx0]
    · rw [pathProb_append _ θ t h hh y]
      rcases List.mem_append.1 hx with hx | hx
      · rw [ih hh ⟨x, hx, hx0⟩]; simp
      · simp only [List.mem_singleton] at hx; subst hx; rw [hx0, mul_zero]

/-- the continuation law from a node with positive outcomes lives on the node -/
theorem nodeLaw_mem' (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) {P : Play Θ}
    (hP : nodeLaw G θ t h P ≠ 0) : P ∈ nodeSet p θ t h := by
  obtain ⟨hθ, ht, hadd, hdisc⟩ := nodeLaw_support G θ t h hP
  obtain ⟨hpre, hl, hpos'⟩ := addRun_support G θ t _ h P.hs hadd
  refine ⟨⟨by rw [ht]; exact hpt, fun h0 => hne (List.prefix_nil.1 (h0 ▸ hpre)),
    by rw [ht]; omega, fun x hx => hθ ▸ hpos' hpos x hx, hwf _ _ _ hdisc⟩, hθ, ht, hpre⟩

theorem sum_node_nodeLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) :
    ∑' P, (nodeSet p θ t h).indicator (nodeLaw G θ t h) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact nodeLaw_mem' p G hwf hne hlen hpt hpos ((PMF.mem_support_iff _ _).1 hP)

/-- weight of a subset of a node in the node's first class -/
theorem genLex_S_sub_node {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ nodeSet p θ t h) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      ∑' P, X.indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P := by
  rw [genLex_S_cls]
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · rw [Set.indicator_of_mem hPX]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from fun h' => hPc h'.2)]
      by_contra hc
      obtain ⟨hF, hθ, ht, hpre⟩ := hX hPX
      have hd := devs_of_support E p G θ t h hne hlen P hθ ht hpre (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
      from fun h' => hPX h'.1), Set.indicator_of_notMem hPX]

theorem sum_node_playLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    ∑' P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  have hpt : ∀ P ∈ nodeSet p θ t h, playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * nodeLaw G θ t h P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2, nodeLaw_forced_prefix]
  have : ∀ P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (nodeSet p θ t h).indicator (nodeLaw G θ t h) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf hne hlen hpt0 hpos, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t h hne hpos]
    simp

/-- the weight of a node in its first class -/
theorem genLex_S_node (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    (genLex E p G R).S (nodeSet p θ t h ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  rw [genLex_S_sub_node E p G R hne hlen _ subset_rfl, sum_node_playLaw E p G hwf hne hlen]

/-- the weight of a child node in the parent's first class -/
theorem genLex_S_child (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t) (x : Experiment Θ × ℕ) :
    (genLex E p G R).S (nodeSet p θ t (h ++ [x]) ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) := by
  have hsub : nodeSet p θ t (h ++ [x]) ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h [x]).trans hQ.2.2.2⟩
  rw [genLex_S_sub_node E p G R hne (by omega) _ hsub]
  have hpt : ∀ P ∈ nodeSet p θ t (h ++ [x]), playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) * nodeLaw G θ t (h ++ [x]) P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1
      ((List.prefix_append h [x]).trans hP.2.2.2), nodeLaw_forced_prefix,
      nodeLaw_child G θ t h hlen x P hP.2.1 hP.2.2.1 hP.2.2.2]
    ring
  have : ∀ P, (nodeSet p θ t (h ++ [x])).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) *
        (nodeSet p θ t (h ++ [x])).indicator (nodeLaw G θ t (h ++ [x])) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t (h ++ [x])
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ y ∈ h ++ [x], y.1 θ y.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf (by simp) (by simp; omega) hpt0 hpos, mul_one]
  · push_neg at hpos
    obtain ⟨y, hy, hy0⟩ := hpos
    rcases List.mem_append.1 hy with hy | hy
    · rw [pathProb_eq_zero_of _ θ t h hne ⟨y, hy, hy0⟩]; simp
    · simp only [List.mem_singleton] at hy; subst hy; rw [hy0]; simp

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 5: first classes and the transition conditions. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem ennreal_mul_div_self {a b : ENNReal} (h0 : a ≠ 0) (h1 : a ≠ ⊤) : a * b / a = b :=
  ((ENNReal.eq_div_iff h0 h1).2 rfl).symm

theorem forced_nil (G : SenderStrategy Θ) : forced G [] = G := by
  cases G
  simp [forced]

theorem stepProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≤ 1 := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb]
  | cons y ys ih =>
    intro pre
    simp only [stepProb]
    calc G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys
        ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact ih _
      _ = 1 := by simp

theorem pathProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≤ 1 := by
  cases h with
  | nil => simp [pathProb]
  | cons x0 r =>
    simp only [pathProb]
    calc G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact stepProb_le_one _ _ _ _ _
      _ = 1 := by simp

theorem pathProb_ne_top (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pathProb_le_one G θ t h)

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

/-- the conditional law is a ratio of class weights once the first class is identified -/
theorem genLex_nu_eq (B C : Set (Play Θ)) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu B C =
      (genLex E p G R).S (B ∩ C ∩ (genLex E p G R).cls (R.κ' t s)) /
        (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) := by
  have hex : ∃ P, P ∈ B ∩ (genLex E p G R).cls (R.κ' t s) := by
    by_contra hc
    push_neg at hc
    apply hS
    unfold LexData.S
    exact ENNReal.tsum_eq_zero.2 fun P => Set.indicator_of_notMem (hc P) _
  obtain ⟨P, hPB, hPc⟩ := hex
  have hB : (B ∩ feasibleSet p).Nonempty := ⟨P, hPB, hPc.1⟩
  have hkey : (genLex E p G R).key B hB = R.κ' t s := by
    apply LexData.key_eq
    · exact ⟨P, ⟨hPB, hPc.1⟩, hPc.2⟩
    · intro Q hQ
      obtain ⟨l, hl, hk⟩ := hmin Q hQ
      show R.κ' t s ≤ R.κ' Q.t (devs G Q)
      rw [hl, ← hk]
      rcases eq_or_ne l [] with h0 | h0
      · rw [h0, List.append_nil]
      · exact (R.mono _ _ _ h0).le
  rw [LexData.nu_eq _ B C hB, hkey]

theorem node_hmin {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) :
    ∀ P ∈ nodeSet p θ t h ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
  intro P hP
  obtain ⟨⟨hF, hθ, ht, ys, hys⟩, -⟩ := hP
  refine ⟨expDevs G t h ys ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D, ?_, by rw [ht]⟩
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne]
  simp only [List.append_assoc]

theorem node_W_ne_zero {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hN : (nodeSet p θ t h).Nonempty) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  refine mul_ne_zero (mul_ne_zero (E.prior_pos θ) (hQt ▸ hQF.1)) ?_
  have := pathProb_forced_ne_zero G θ t h hne
    (fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)) [] (by simp)
  rwa [List.append_nil] at this

theorem node_W_ne_top {θ : Θ} {t : ℕ} {h : Hist Θ} :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (pathProb_ne_top _ _ _ _)

theorem node_len {θ : Θ} {t : ℕ} {h : Hist Θ} (hN : (nodeSet p θ t h).Nonempty) :
    h.length ≤ t + 1 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have := hQpre.length_le
  have := hQF.2.2.1
  omega

/-- `IsInduced.exp` for the generic lexicographic CPS -/
theorem genLex_exp (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ) (s : ℕ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ t (h ++ [(σ, s)])) =
      G.next t h (some σ) * σ θ s := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hsub : nodeSet p θ t h ∩ nodeSet p θ t (h ++ [(σ, s)]) = nodeSet p θ t (h ++ [(σ, s)]) :=
    Set.inter_eq_right.2
      (fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h _).trans hQ.2.2.2⟩)
  rw [hsub, genLex_S_child E p G R hwf hne hlen, hS]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)

/-- the sum over a disclosure node of a function of the disclosed set -/
theorem tsum_discSet {θ : Θ} {t : ℕ} {hs : Hist Θ} (hpt : p t ≠ 0) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0) (f : Finset ℕ → ENNReal)
    (hf : ∀ D, f D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)) :
    ∑' P, (discSet p θ t hs).indicator (fun P => f P.D) P = ∑' D, f D := by
  let g : Finset ℕ → Play Θ := fun D => ⟨θ, t, hs, D⟩
  have hg : Function.Injective g := fun D D' h => by simp only [g, Play.mk.injEq] at h; exact h.2.2.2
  rw [← hg.tsum_eq]
  · refine tsum_congr fun D => ?_
    by_cases hD : D ⊆ Finset.Icc 1 (hs.length - 1)
    · rw [Set.indicator_of_mem (show g D ∈ discSet p θ t hs from
        ⟨⟨hpt, hne, hlen, hpos, hD⟩, rfl, rfl, rfl⟩)]
    · rw [Set.indicator_of_notMem (show g D ∉ discSet p θ t hs from fun h' => hD h'.1.2.2.2.2)]
      by_contra hc
      exact hD (hf D (Ne.symm hc))
  · intro P hP
    have hPm : P ∈ discSet p θ t hs := by
      by_contra hc; exact hP (Set.indicator_of_notMem hc _)
    obtain ⟨-, hθ, ht, hhs⟩ := hPm
    refine ⟨P.D, ?_⟩
    obtain ⟨θ', t', hs', D'⟩ := P
    simp only at hθ ht hhs
    simp [g, hθ, ht, hhs]

/-- `IsInduced.stop` for the generic lexicographic CPS -/
theorem genLex_stop (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (discSet p θ t h) = G.next t h none := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hdsub : discSet p θ t h ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, by rw [hQ.2.2.2]⟩
  rw [Set.inter_eq_right.2 hdsub, genLex_S_sub_node E p G R hne (by omega) _ hdsub, hS]
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)
  have heq : ∀ P, (discSet p θ t h).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * G.next t h none *
        (discSet p θ t h).indicator (fun P => G.disclose t h P.D) P := by
    intro P
    by_cases hP : P ∈ discSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP,
        playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1 (by rw [hP.2.2.2]),
        nodeLaw_forced_prefix, nodeLaw_stop G θ t h hlen P hP.2.1 hP.2.2.1 hP.2.2.2]
      ring
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [heq]
  rw [ENNReal.tsum_mul_left, tsum_discSet p hpt hne (by omega) hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 6: the root, initial and disclosure conditions. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem prefDevs_single (t : ℕ) (x0 : Experiment Θ × ℕ) :
    prefDevs G t [x0] = if G.init x0.1 = 0 then [(0, SAct.exp x0.1)] else [] := by
  simp [prefDevs, expDevs]

theorem pathProb_single (θ : Θ) (t : ℕ) (x0 : Experiment Θ × ℕ) :
    pathProb G θ t [x0] = G.init x0.1 * x0.1 θ x0.2 := by
  simp [pathProb, stepProb]

/-- support of the play law of `G` -/
theorem playLaw_support (hwf : WellFormed G) (P : Play Θ) (hP : playLaw E p G P ≠ 0) :
    P ∈ feasibleSet p ∧ devs G P = [] := by
  have hP' := hP
  rw [playLaw_apply] at hP'
  have hpt : p P.t ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  have hfh : G.fullHistLaw P.θ P.t P.hs ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  cases hhs : P.hs with
  | nil => rw [hhs, fullHistLaw_nil] at hfh; exact absurd rfl hfh
  | cons x0 r =>
    rw [hhs, fullHistLaw_cons] at hfh
    have hinit : G.init x0.1 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hnat : x0.1 P.θ x0.2 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hpre : [x0] <+: P.hs := by rw [hhs]; exact List.prefix_cons_inj x0 |>.2 (List.nil_prefix)
    have hlen : [x0].length ≤ P.t + 1 := by simp
    have hpd : prefDevs G P.t [x0] = [] := by rw [prefDevs_single]; simp [hinit]
    have hPL : playLaw E p (forced G (prefDevs G P.t [x0])) P ≠ 0 := by rw [hpd, forced_nil]; exact hP
    have hdev := devs_of_support E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre hPL
    rw [playLaw_node E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre] at hP
    have hN : nodeLaw G P.θ P.t [x0] P ≠ 0 := fun h0 => hP (by rw [h0, mul_zero])
    have hmem := nodeLaw_mem' p G hwf (by simp) hlen hpt
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnat) hN
    exact ⟨hmem.1, hdev.trans hpd⟩

/-- the play law of `G` lives on the feasible plays -/
theorem sum_feasible_playLaw (hwf : WellFormed G) :
    ∑' P, (feasibleSet p).indicator (playLaw E p G) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact (playLaw_support E p G hwf P ((PMF.mem_support_iff _ _).1 hP)).1

/-- the marginal of the play law on `(θ, t)` -/
theorem sum_theta_t_playLaw (θ : Θ) (t : ℕ) :
    ∑' P, {P : Play Θ | P.θ = θ ∧ P.t = t}.indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← PMF.toOuterMeasure_apply]
  unfold playLaw
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single θ]
  · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single t]
    · congr 1
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 ?_, mul_one]
      intro P hP
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ⟨rfl, rfl⟩
    · intro t' ht'
      rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
      rw [Set.disjoint_left]
      intro P hP hPS
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ht' hPS.2
  · intro θ' hθ'
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
    rw [Set.disjoint_left]
    intro P hP hPS
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
    obtain ⟨t', -, hs, -, D, -, rfl⟩ := hP
    exact hθ' hPS.1

theorem sum_root_node (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    ∑' P, (nodeSet p θ t []).indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← sum_theta_t_playLaw E p G θ t]
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ nodeSet p θ t []
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
      from ⟨hP.2.1, hP.2.2.1⟩)]
  · rw [Set.indicator_of_notMem hP]
    by_cases hS : P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
    · rw [Set.indicator_of_mem hS]
      by_contra hc
      exact hP ⟨(playLaw_support E p G hwf P (Ne.symm hc)).1, hS.1, hS.2, List.nil_prefix⟩
    · rw [Set.indicator_of_notMem hS]

/-- weight of a set of feasible plays in the root class -/
theorem genLex_S_root (hwf : WellFormed G) (t : ℕ) (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) :
    (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t [])) =
      ∑' P, B.indicator (playLaw E p G) P := by
  rw [genLex_S_cls, forced_nil]
  refine tsum_congr fun P => ?_
  by_cases hPB : P ∈ B
  · rw [Set.indicator_of_mem hPB]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t [])
    · rw [Set.indicator_of_mem (show P ∈ B ∩ (genLex E p G R).cls (R.κ' t []) from ⟨hPB, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
        fun h' => hPc h'.2)]
      by_contra hc
      have hs := (playLaw_support E p G hwf P (Ne.symm hc)).2
      exact hPc ⟨hB hPB, by
        show R.κ' P.t (devs G P) = _
        rw [hs]; exact R.share _ _ _ (by simp)⟩
  · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
      fun h' => hPB h'.1), Set.indicator_of_notMem hPB]

theorem root_hmin (B : Set (Play Θ)) (t : ℕ) :
    ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = [] ++ l ∧ R.κ' P.t [] = R.κ' t [] :=
  fun P _ => ⟨devs G P, rfl, R.share _ _ _ (by simp)⟩

/-- `IsInduced.root` -/
theorem genLex_root (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    (genLex E p G R).nu (feasibleSet p) (nodeSet p θ t []) = E.prior θ * p t := by
  have hS1 := genLex_S_root E p G R hwf t (feasibleSet p) subset_rfl
  rw [sum_feasible_playLaw E p G hwf] at hS1
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact one_ne_zero), hS1,
    div_one, show feasibleSet p ∩ nodeSet p θ t [] = nodeSet p θ t [] from
      Set.inter_eq_right.2 (fun P hP => hP.1),
    genLex_S_root E p G R hwf t _ (fun P hP => hP.1), sum_root_node E p G hwf]

/-- `IsInduced.init` -/
theorem genLex_init (hwf : WellFormed G) (θ : Θ) (t : ℕ) (σ₀ : Experiment Θ) (s₀ : ℕ)
    (hN : (nodeSet p θ t []).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ t [(σ₀, s₀)]) = G.init σ₀ * σ₀ θ s₀ := by
  obtain ⟨Q, hQF, hQθ, hQt, -⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hS1 := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at hS1
  have hW : E.prior θ * p t ≠ 0 := mul_ne_zero (E.prior_pos θ) hpt
  have hWt : E.prior θ * p t ≠ ⊤ := ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact hW), hS1]
  have hsub : nodeSet p θ t [] ∩ nodeSet p θ t [(σ₀, s₀)] = nodeSet p θ t [(σ₀, s₀)] :=
    Set.inter_eq_right.2 (fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1, List.nil_prefix⟩)
  rw [hsub]
  by_cases hinit : G.init σ₀ = 0
  · have h0 : nodeSet p θ t [(σ₀, s₀)] ∩ (genLex E p G R).cls (R.κ' t []) = ∅ := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hP hPc
      have hd := R.inj _ _ _ _ hPc.2
      obtain ⟨-, -, ht, ys, hys⟩ := hP
      unfold devs at hd
      rw [← hys, List.singleton_append, ← List.singleton_append,
        prefDevs_append G _ [(σ₀, s₀)] ys (by simp), prefDevs_single] at hd
      simp [hinit] at hd
    rw [LexData.S_empty_of _ h0, hinit, zero_mul, ENNReal.zero_div]
  · have hpd : prefDevs G t [(σ₀, s₀)] = [] := by rw [prefDevs_single]; simp [hinit]
    have hS2 := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
    rw [hpd, forced_nil, pathProb_single] at hS2
    rw [hS2]
    exact ennreal_mul_div_self hW hWt

/-- the forced law at a disclosure node -/
theorem playLaw_at_disc (s : Sig Θ) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = hs) :
    playLaw E p (forced G s) P = E.prior θ * p t * pathProb (forced G s) θ t hs *
      (if hs.length ≤ t then (forced G s).next t hs none else 1) *
      (forced G s).disclose t hs P.D := by
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])]
  split_ifs with hl
  · rw [nodeLaw_stop _ θ t hs hl P hθ ht hP]; ring
  · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP]; ring

/-- the stop factor of the disclosure class is positive -/
theorem stopF_ne_zero (t : ℕ) (hs : Hist Θ) (l : Sig Θ) (hl : ∀ e ∈ l, ∀ σ, e ≠ (hs.length, SAct.exp σ))
    (hl' : ∀ e ∈ l, e ≠ (hs.length, SAct.stop)) :
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs ++ l)).next t hs none
      else 1) ≠ 0 := by
  split_ifs with hlen
  · have hpre := prefDevs_pos G t hs
    have hnoexp : ∀ σ, (hs.length, SAct.exp σ) ∉ prefDevs G t hs ++ stopDevs G t hs ++ l := by
      intro σ hσ
      simp only [List.mem_append] at hσ
      rcases hσ with (h1 | h1) | h1
      · have := hpre _ h1; simp at this
      · simp [stopDevs] at h1
      · exact hl _ h1 σ rfl
    by_cases hn : G.next t hs none = 0
    · rw [forced_next_stop G _ t hs ?_ hnoexp]
      · simp
      · simp [stopDevs, hn, hlen]
    · rw [forced_next_nostop G _ t hs ?_ hnoexp]
      · exact hn
      · intro h1
        simp only [List.mem_append] at h1
        rcases h1 with (h1 | h1) | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs, hn] at h1
        · exact hl' _ h1 rfl
  · exact one_ne_zero

theorem disc_hmin (θ : Θ) (t : ℕ) (hs : Hist Θ) :
    ∀ P ∈ discSet p θ t hs ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t hs ++ stopDevs G t hs) ++ l ∧
        R.κ' P.t (prefDevs G t hs ++ stopDevs G t hs) =
          R.κ' t (prefDevs G t hs ++ stopDevs G t hs) := by
  intro P hP
  obtain ⟨⟨-, -, ht, hhs⟩, -⟩ := hP
  exact ⟨discDevs G t hs P.D, by unfold devs; rw [ht, hhs], by rw [ht]⟩

/-- the weight of (part of) a disclosure node in its first class -/
theorem genLex_S_disc (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ discSet p θ t hs) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      ∑' P, X.indicator (fun P => E.prior θ * p t *
        pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
        (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none
          else 1) * G.disclose t hs P.D) P := by
  rw [genLex_S_cls]
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs = G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    have hpre := prefDevs_pos G t hs
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · obtain ⟨hF, hθ, ht, hP⟩ := hX hPX
    rw [Set.indicator_of_mem hPX]
    rw [← hfd, ← playLaw_at_disc E p G _ θ t hs hne hlen P hθ ht hP]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ _ from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPc h'.2)]
      by_contra hc
      have hd := devs_of_support_disc E p G θ t hs hne hlen P hθ ht hP (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPX h'.1),
      Set.indicator_of_notMem hPX]

/-- `IsInduced.disc` -/
theorem genLex_disc (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hN : (discSet p θ t hs).Nonempty) :
    (genLex E p G R).nu (discSet p θ t hs) (leafSet p θ t hs D) = G.disclose t hs D := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hlen : hs.length ≤ t + 1 := hQhs ▸ hQt ▸ hQF.2.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set W := E.prior θ * p t * pathProb (forced G s1) θ t hs *
    (if hs.length ≤ t then (forced G s1).next t hs none else 1) with hWdef
  have hW0 : W ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
    · have := pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
        intro e he; simp [stopDevs] at he; rw [he.2])
      exact this
    · have := stopF_ne_zero G t hs [] (by simp) (by simp)
      simpa using this
  have hWt : W ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)) (pathProb_ne_top _ _ _ _)) ?_
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.one_ne_top
  have hS1 := genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl
  have hsum : ∀ X : Set (Play Θ), X ⊆ discSet p θ t hs →
      ∑' P, X.indicator (fun P => W * G.disclose t hs P.D) P =
        W * ∑' P, X.indicator (fun P => G.disclose t hs P.D) P := by
    intro X _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  rw [hsum _ subset_rfl, tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one] at hS1
  rw [genLex_nu_eq E p G R _ _ t s1 (disc_hmin p G R θ t hs) (by rw [hS1]; exact hW0), hS1]
  have hleaf : discSet p θ t hs ∩ leafSet p θ t hs D ⊆ discSet p θ t hs := Set.inter_subset_left
  rw [genLex_S_disc E p G R θ t hs hne hlen _ hleaf, hsum _ hleaf]
  have : ∑' P, (discSet p θ t hs ∩ leafSet p θ t hs D).indicator
      (fun P => G.disclose t hs P.D) P =
      ∑' P, (discSet p θ t hs).indicator
        (fun P => if P.D = D then G.disclose t hs P.D else 0) P := by
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP]
      by_cases hD : P.D = D
      · rw [if_pos hD, Set.indicator_of_mem (show P ∈ discSet p θ t hs ∩ leafSet p θ t hs D from
          ⟨hP, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hD⟩)]
      · rw [if_neg hD, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ leafSet p θ t hs D
          from fun h' => hD h'.2.2.2.2.2)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ _
        from fun h' => hP h'.1)]
  rw [this, tsum_discSet p hpt hne hlen hpos (fun D' => if D' = D then G.disclose t hs D' else 0) (by
    intro D' hD'
    split_ifs at hD' with h1
    · exact hwf _ _ _ hD'
    · exact absurd rfl hD')]
  rw [tsum_ite_eq]
  exact ennreal_mul_div_self hW0 hWt

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 7: the odds conditions and the induced CPS. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem oddsCond_of {ν : ConditionalLaw (Play Θ)} {X Y X' Y' : Set (Play Θ)}
    {qx qy a b a' b' : ENNReal} (h1 : ν (X ∪ Y) X = a / (a + b)) (h2 : ν (X ∪ Y) Y = b / (a + b))
    (h3 : ν (X' ∪ Y') X' = a' / (a' + b')) (h4 : ν (X' ∪ Y') Y' = b' / (a' + b'))
    (hc : a' * qy * b = b' * qx * a) : OddsCond ν X Y X' Y' qx qy := by
  unfold OddsCond
  rw [h1, h2, h3, h4]
  simp only [div_eq_mul_inv]
  calc a' * (a' + b')⁻¹ * qy * (b * (a + b)⁻¹)
      = (a' * qy * b) * ((a' + b')⁻¹ * (a + b)⁻¹) := by ring
    _ = (b' * qx * a) * ((a' + b')⁻¹ * (a + b)⁻¹) := by rw [hc]
    _ = b' * (a' + b')⁻¹ * qx * (a * (a + b)⁻¹) := by ring

theorem oddsCond_self (ν : ConditionalLaw (Play Θ)) (X X' : Set (Play Θ)) (q : ENNReal) :
    OddsCond ν X X X' X' q q := rfl

theorem pathProb_cross (G G' : SenderStrategy Θ) (θ θ' : Θ) (t : ℕ) :
    ∀ h : Hist Θ, pathProb G θ t h * pathProb G' θ' t h =
      pathProb G θ' t h * pathProb G' θ t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => simp [pathProb]
  | append_singleton h y ih =>
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb_single]
      ring
    · rw [pathProb_append _ θ t h hh, pathProb_append _ θ' t h hh, pathProb_append _ θ' t h hh,
        pathProb_append _ θ t h hh]
      calc pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 *
            (pathProb G' θ' t h * G'.next t h (some y.1) * y.1 θ' y.2)
          = (pathProb G θ t h * pathProb G' θ' t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by ring
        _ = (pathProb G θ' t h * pathProb G' θ t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by
            rw [ih]
        _ = _ := by ring

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem genLex_S_union (X Y C : Set (Play Θ)) (hXY : Disjoint X Y) :
    (genLex E p G R).S ((X ∪ Y) ∩ C) = (genLex E p G R).S (X ∩ C) + (genLex E p G R).S (Y ∩ C) := by
  unfold LexData.S
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun P => ?_
  rw [Set.union_inter_distrib_right, Set.indicator_union_of_disjoint]
  exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hXY

theorem nu_of_empty (B C : Set (Play Θ)) (hB : ¬ (B ∩ feasibleSet p).Nonempty) :
    (genLex E p G R).nu B C = 0 := by
  unfold LexData.nu; rw [dif_neg hB]

theorem genLex_pair (X Y : Set (Play Θ)) (hXY : Disjoint X Y) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
      (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu (X ∪ Y) X = (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) ∧
    (genLex E p G R).nu (X ∪ Y) Y = (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) := by
  have hU := genLex_S_union E p G R X Y ((genLex E p G R).cls (R.κ' t s)) hXY
  rw [← hU] at hS
  rw [genLex_nu_eq E p G R _ _ t s hmin hS, genLex_nu_eq E p G R _ _ t s hmin hS, hU,
    Set.inter_eq_right.2 Set.subset_union_left, Set.inter_eq_right.2 Set.subset_union_right]
  exact ⟨rfl, rfl⟩

/-- the odds condition from the weights of two pairs of sets -/
theorem genLex_odds (X Y X' Y' : Set (Play Θ)) (qx qy : ENNReal) (hXY : Disjoint X Y)
    (hXY' : Disjoint X' Y') (t t' : ℕ) (s s' : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hmin' : ∀ P ∈ (X' ∪ Y') ∩ feasibleSet p, ∃ l, devs G P = s' ++ l ∧ R.κ' P.t s' = R.κ' t' s')
    (a b a' b' : ENNReal)
    (ha : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) = a)
    (hb : (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) = b)
    (ha' : (genLex E p G R).S (X' ∩ (genLex E p G R).cls (R.κ' t' s')) = a')
    (hb' : (genLex E p G R).S (Y' ∩ (genLex E p G R).cls (R.κ' t' s')) = b')
    (hne : ((X ∪ Y) ∩ feasibleSet p).Nonempty → a + b ≠ 0)
    (hne' : ((X' ∪ Y') ∩ feasibleSet p).Nonempty → a' + b' ≠ 0)
    (hc : a' * qy * b = b' * qx * a) : OddsCond (genLex E p G R).nu X Y X' Y' qx qy := by
  by_cases h1 : ((X ∪ Y) ∩ feasibleSet p).Nonempty
  · by_cases h2 : ((X' ∪ Y') ∩ feasibleSet p).Nonempty
    · obtain ⟨e1, e2⟩ := genLex_pair E p G R X Y hXY t s hmin (by rw [ha, hb]; exact hne h1)
      have hS' := hne' h2
      rw [← ha', ← hb'] at hS'
      obtain ⟨e3, e4⟩ := genLex_pair E p G R X' Y' hXY' t' s' hmin' hS'
      rw [ha, hb] at e1 e2
      rw [ha', hb'] at e3 e4
      exact oddsCond_of e1 e2 e3 e4 hc
    · unfold OddsCond
      rw [nu_of_empty E p G R _ _ h2, nu_of_empty E p G R _ _ h2]
      simp
  · unfold OddsCond
    rw [nu_of_empty E p G R _ _ h1, nu_of_empty E p G R _ _ h1]
    simp

theorem node_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (h h' : Hist Θ) :
    Disjoint (nodeSet p θ t h) (nodeSet p θ' t h') :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)

theorem nodeW_of_mem {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) {P : Play Θ}
    (hP : P ∈ nodeSet p θ t h) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 :=
  node_W_ne_zero E p G hne ⟨P, hP⟩

/-- `IsInduced.odds_exp` -/
theorem genLex_odds_exp (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ)
    (s : ℕ) (hne : h ≠ []) (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h)
      (nodeSet p θ t (h ++ [(σ, s)])) (nodeSet p θ' t (h ++ [(σ, s)])) (σ θ s) (σ θ' s) := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hne' : h ++ [(σ, s)] ≠ [] := by simp
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (nodeSet p θ t (h ++ [(σ, s)]) ∪ nodeSet p θ' t (h ++ [(σ, s)])) ∩
      feasibleSet p, ∃ l, devs G P = prefDevs G t (h ++ [(σ, s)]) ++ l ∧
        R.κ' P.t (prefDevs G t (h ++ [(σ, s)])) = R.κ' t (prefDevs G t (h ++ [(σ, s)])) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (node_disjoint p hθ t _ _) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).2
  · rw [pathProb_append _ θ t h hne, pathProb_append _ θ' t h hne]
    dsimp only
    have hc := pathProb_cross (forced G (prefDevs G t (h ++ [(σ, s)])))
      (forced G (prefDevs G t h)) θ θ' t h
    set n := (forced G (prefDevs G t (h ++ [(σ, s)]))).next t h (some σ)
    calc E.prior θ * p t * (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h * n * σ θ s) *
          σ θ' s * (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 8: the remaining odds conditions, and every well-formed sender
strategy induces a CPS. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play


variable {Θ : Type u} {A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

/-- the weight of a disclosure node in its first class -/
noncomputable def discW (θ : Θ) (t : ℕ) (hs : Hist Θ) : ENNReal :=
  E.prior θ * p t * pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none else 1)

theorem genLex_S_disc_full (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) :
    (genLex E p G R).S (discSet p θ t hs ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      discW E p G θ t hs := by
  rw [genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl]
  have hsum : ∑' P, (discSet p θ t hs).indicator (fun P => discW E p G θ t hs *
      G.disclose t hs P.D) P = discW E p G θ t hs *
        ∑' P, (discSet p θ t hs).indicator (fun P => G.disclose t hs P.D) P := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  unfold discW at hsum ⊢
  rw [hsum]
  by_cases hpt : p t = 0
  · simp [hpt]
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · rw [tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD), PMF.tsum_coe, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t hs hne hpos]
    simp

theorem discW_ne_zero (θ : Θ) (t : ℕ) (hs : Hist Θ) (hN : (discSet p θ t hs).Nonempty) :
    discW E p G θ t hs ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
  · exact pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
      intro e he; simp [stopDevs] at he; rw [he.2])
  · have := stopF_ne_zero G t hs [] (by simp) (by simp)
    simpa using this

theorem disc_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (hs : Hist Θ) :
    Disjoint (discSet p θ t hs) (discSet p θ' t hs) :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)

/-- `IsInduced.odds_stop` -/
theorem genLex_odds_stop (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h) (discSet p θ t h)
      (discSet p θ' t h) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (discSet p θ t h ∪ discSet p θ' t h) ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t h ++ stopDevs G t h) ++ l ∧
        R.κ' P.t (prefDevs G t h ++ stopDevs G t h) = R.κ' t (prefDevs G t h ++ stopDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t h P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t h P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (disc_disjoint p hθ t h) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_disc_full E p G R hwf θ t h hne (by omega))
    (genLex_S_disc_full E p G R hwf θ' t h hne (by omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t h ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t h ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · unfold discW
    have hc := pathProb_cross (forced G (prefDevs G t h ++ stopDevs G t h))
      (forced G (prefDevs G t h)) θ θ' t h
    set F := (if h.length ≤ t then (forced G (prefDevs G t h ++ stopDevs G t h)).next t h none
      else 1)
    calc E.prior θ * p t * pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h * F * 1 *
          (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring

/-- `IsInduced.odds_disc` -/
theorem genLex_odds_disc (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    OddsCond (genLex E p G R).nu (discSet p θ t hs) (discSet p θ' t hs) (leafSet p θ t hs D)
      (leafSet p θ' t hs D) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  by_cases hok : hs ≠ [] ∧ hs.length ≤ t + 1
  swap
  · have h0 : ¬ ((discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p).Nonempty := by
      rintro ⟨P, hP | hP, hF⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
    unfold OddsCond
    rw [nu_of_empty E p G R _ _ h0, nu_of_empty E p G R _ _ h0]
    simp
  obtain ⟨hne, hlen⟩ := hok
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set s2 := s1 ++ discDevs G t hs D
  have hmin : ∀ P ∈ (discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p, ∃ l,
      devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t hs P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t hs P ⟨hP, hF⟩
  have hdevs : ∀ θ'' P, P ∈ leafSet p θ'' t hs D → devs G P = s2 := by
    intro θ'' P hP
    obtain ⟨-, -, ht, hhs, hD⟩ := hP
    unfold devs; rw [ht, hhs, hD]
  have hmin' : ∀ P ∈ (leafSet p θ t hs D ∪ leafSet p θ' t hs D) ∩ feasibleSet p, ∃ l,
      devs G P = s2 ++ l ∧ R.κ' P.t s2 = R.κ' t s2 := by
    rintro P ⟨hP | hP, hF⟩
    · exact ⟨[], by rw [hdevs θ P hP, List.append_nil], by rw [hP.2.2.1]⟩
    · exact ⟨[], by rw [hdevs θ' P hP, List.append_nil], by rw [hP.2.2.1]⟩
  have hleafS : ∀ θ'', (genLex E p G R).S (leafSet p θ'' t hs D ∩
      (genLex E p G R).cls (R.κ' t s2)) =
      ∑' P, (leafSet p θ'' t hs D).indicator (fun P => playLaw E p (forced G s2) P) P := by
    intro θ''
    rw [genLex_S_cls]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ leafSet p θ'' t hs D
    · have hc : P ∈ (genLex E p G R).cls (R.κ' t s2) :=
        ⟨hP.1, by show R.κ' P.t (devs G P) = _; rw [hdevs θ'' P hP, hP.2.2.1]⟩
      rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from ⟨hP, hc⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from fun h' => hP h'.1)]
  have hleafV : ∀ θ'' P, P ∈ leafSet p θ'' t hs D →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q =
        playLaw E p (forced G s2) P := by
    intro θ'' P hP
    have hsing : leafSet p θ'' t hs D = {P} := by
      have := leafSet_eq_singleton hP.1
      rw [hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2] at this
      exact this
    rw [hsing, tsum_eq_single P]
    · rw [Set.indicator_of_mem (Set.mem_singleton P)]
    · intro Q hQ
      rw [Set.indicator_of_notMem (by simpa using hQ)]
  have hleaf0 : ∀ θ'', (leafSet p θ'' t hs D) = ∅ →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q = 0 := by
    intro θ'' h0; rw [h0]; simp
  refine genLex_odds E p G R _ _ _ _ _ _ (disc_disjoint p hθ t hs)
    (Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)) t t _ _ hmin hmin'
    _ _ _ _ (genLex_S_disc_full E p G R hwf θ t hs hne hlen)
    (genLex_S_disc_full E p G R hwf θ' t hs hne hlen) (hleafS θ) (hleafS θ') ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t hs ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t hs ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, hF⟩
    · intro h0
      have := (add_eq_zero.1 h0).1
      rw [hleafV θ P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ P hP]; exact this)
    · intro h0
      have := (add_eq_zero.1 h0).2
      rw [hleafV θ' P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ' P hP]; exact this)
  · -- cross identity
    have hzero : ∀ θ₁ θ₂, (∃ P, P ∈ leafSet p θ₁ t hs D) → leafSet p θ₂ t hs D = ∅ →
        discW E p G θ₂ t hs = 0 := by
      intro θ₁ θ₂ ⟨P, hP⟩ h0
      unfold discW
      have : ∃ x ∈ hs, x.1 θ₂ x.2 = 0 := by
        by_contra hc
        push_neg at hc
        have hm : (⟨θ₂, t, hs, D⟩ : Play Θ) ∈ leafSet p θ₂ t hs D := by
          obtain ⟨hF, -, ht, hhs, hD⟩ := hP
          refine ⟨⟨ht ▸ hF.1, hne, by omega, hc, hhs ▸ hD ▸ hF.2.2.2.2⟩, rfl, rfl, rfl, rfl⟩
        rw [h0] at hm; exact hm
      rw [pathProb_eq_zero_of _ θ₂ t hs hne this]
      simp
    by_cases h1 : ∃ P, P ∈ leafSet p θ t hs D
    · by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · obtain ⟨P, hP⟩ := h1
        obtain ⟨P', hP'⟩ := h2
        rw [hleafV θ P hP, hleafV θ' P' hP',
          playLaw_at_disc E p G s2 θ t hs hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2.1,
          playLaw_at_disc E p G s2 θ' t hs hne hlen P' hP'.2.1 hP'.2.2.1 hP'.2.2.2.1,
          hP.2.2.2.2, hP'.2.2.2.2]
        unfold discW
        have hc := pathProb_cross (forced G s2) (forced G s1) θ θ' t hs
        set F2 := (if hs.length ≤ t then (forced G s2).next t hs none else 1)
        set F1 := (if hs.length ≤ t then (forced G s1).next t hs none else 1)
        set d := (forced G s2).disclose t hs D
        calc E.prior θ * p t * pathProb (forced G s2) θ t hs * F2 * d * 1 *
              (E.prior θ' * p t * pathProb (forced G s1) θ' t hs * F1)
            = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ t hs * pathProb (forced G s1) θ' t hs) := by ring
          _ = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ' t hs * pathProb (forced G s1) θ t hs) := by rw [hc]
          _ = _ := by ring
      · push_neg at h2
        have he : leafSet p θ' t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h2
        rw [hleaf0 θ' he, hzero θ θ' h1 he]
        simp
    · push_neg at h1
      have he : leafSet p θ t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h1
      rw [hleaf0 θ he]
      by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · rw [hzero θ' θ h2 he]; simp
      · push_neg at h2
        rw [hleaf0 θ' (Set.eq_empty_iff_forall_notMem.2 h2)]
        simp

/-- `IsInduced.odds_init` -/
theorem genLex_odds_init (hwf : WellFormed G) (θ θ' : Θ) (t t' : ℕ) (σ₀ : Experiment Θ)
    (s₀ : ℕ) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ' t' [])
      (nodeSet p θ t [(σ₀, s₀)]) (nodeSet p θ' t' [(σ₀, s₀)]) (σ₀ θ s₀) (σ₀ θ' s₀) := by
  by_cases hθt : θ = θ' ∧ t = t'
  · obtain ⟨rfl, rfl⟩ := hθt; exact oddsCond_self _ _ _ _
  have hdis : ∀ h h' : Hist Θ, Disjoint (nodeSet p θ t h) (nodeSet p θ' t' h') :=
    fun h h' => Set.disjoint_left.2 fun P hP hP' =>
      hθt ⟨hP.2.1.symm.trans hP'.2.1, hP.2.2.1.symm.trans hP'.2.2.1⟩
  set s1 := prefDevs G t [(σ₀, s₀)]
  have hs1 : prefDevs G t' [(σ₀, s₀)] = s1 := by simp only [s1, prefDevs_single]
  have hpos0 : ∀ e ∈ s1, e.1 = 0 := by
    intro e he; simp only [s1, prefDevs_single] at he; split_ifs at he <;> simp_all
  have hk1 : R.κ' t' s1 = R.κ' t s1 := R.share _ _ _ hpos0
  have hk0 : R.κ' t' [] = R.κ' t [] := R.share _ _ _ (by simp)
  have hmin' : ∀ P ∈ (nodeSet p θ t [(σ₀, s₀)] ∪ nodeSet p θ' t' [(σ₀, s₀)]) ∩ feasibleSet p,
      ∃ l, devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R (by simp) P ⟨hP, hF⟩
    · obtain ⟨l, hl, hk⟩ := node_hmin p G R (by simp) P ⟨hP, hF⟩
      rw [hs1] at hl hk
      exact ⟨l, hl, hk.trans hk1⟩
  have ha := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at ha
  have hb := genLex_S_root E p G R hwf t' (nodeSet p θ' t' []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf, hk0] at hb
  have ha' := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single] at ha'
  have hb' := genLex_S_node E p G R hwf (θ := θ') (t := t') (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single, hs1, hk1] at hb'
  refine genLex_odds E p G R _ _ _ _ _ _ (hdis _ _) (hdis _ _) t t _ _
    (root_hmin p G R _ t) hmin' _ _ _ _ ha hb ha' hb' ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => mul_ne_zero (E.prior_pos θ) (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).1
    · exact fun h0 => mul_ne_zero (E.prior_pos θ') (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single] at this
      exact this (add_eq_zero.1 h0).1
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single, hs1] at this
      exact this (add_eq_zero.1 h0).2
  · dsimp only
    ring

/-- the generic lexicographic CPS is induced by `G` -/
theorem genLex_isInduced (hwf : WellFormed G) : IsInduced E p G (genLex E p G R).nu where
  root := genLex_root E p G R hwf
  init := genLex_init E p G R hwf
  exp := fun θ t h σ s hne hlen hN => genLex_exp E p G R hwf θ t h σ s hne hlen hN
  stop := fun θ t h hne hlen hN => genLex_stop E p G R hwf θ t h hne hlen hN
  disc := genLex_disc E p G R hwf
  odds_init := genLex_odds_init E p G R hwf
  odds_exp := fun θ θ' t h σ s hne hlen => genLex_odds_exp E p G R hwf θ θ' t h σ s hne hlen
  odds_stop := fun θ θ' t h hne hlen => genLex_odds_stop E p G R hwf θ θ' t h hne hlen
  odds_disc := genLex_odds_disc E p G R hwf

/-- the default ranking: by the number of deviations, then by a well-order of signatures -/
noncomputable def defaultRank (Θ : Type u) : GenRank Θ (Lex (ℕ × Ordinal.{u})) where
  κ' _ s := toLex (s.length, Ordinal.typein (@WellOrderingRel (Sig Θ)) s)
  inj t t' s s' h := by
    have h2 := congrArg (fun x => (ofLex x).2) h
    simp only [ofLex_toLex] at h2
    exact (Function.Embedding.apply_eq_iff_eq
      (Ordinal.typein (@WellOrderingRel (Sig Θ))).toEmbedding s s').mp h2
  mono t s l hl := by
    rw [Prod.Lex.toLex_lt_toLex]
    left
    simp only [List.length_append]
    have : 0 < l.length := List.length_pos_iff.2 hl
    omega
  share _ _ _ _ := rfl

/-- every well-formed sender strategy induces an all-set CPS -/
theorem exists_induced (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (hwf : WellFormed G) : ∃ ν : ConditionalLaw (Play Θ), IsCPS p ν ∧ IsInduced E p G ν :=
  ⟨(genLex E p G (defaultRank Θ)).nu, (genLex E p G (defaultRank Θ)).isCPS,
    genLex_isInduced E p G (defaultRank Θ) hwf⟩

end Infra

end SelectiveDisclosure


/-! The rank used for the existence construction with unboundedly many types:
`(#disclosure deviations, exhausted?, #stop deviations, length, well-order code)`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} [Fintype Θ] [DecidableEq Θ]

/-- is the entry a disclosure deviation -/
def isDisc : ℕ × SAct Θ → Bool
  | (_, SAct.disc _) => true
  | _ => false

/-- is the entry a stop deviation -/
def isStop : ℕ × SAct Θ → Bool
  | (_, SAct.stop) => true
  | _ => false

/-- number of disclosure deviations -/
def nDisc (s : Sig Θ) : ℕ := (s.filter isDisc).length

/-- number of stop deviations -/
def nStop (s : Sig Θ) : ℕ := (s.filter isStop).length

open Classical in
/-- the signature deviates at the last experiment slot `t ≥ 1` of type `t` -/
noncomputable def exh (t : ℕ) (s : Sig Θ) : ℕ :=
  if 1 ≤ t ∧ ∃ σ, (t, SAct.exp σ) ∈ s then 1 else 0

/-- well-order code of signatures -/
noncomputable def wcode (s : Sig Θ) : Ordinal.{u} := Ordinal.typein (@WellOrderingRel (Sig Θ)) s

theorem wcode_inj : Function.Injective (wcode (Θ := Θ)) := fun a b h =>
  (Function.Embedding.apply_eq_iff_eq (Ordinal.typein WellOrderingRel).toEmbedding a b).mp h

/-- the rank key -/
abbrev RK := Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Ordinal.{u}))))

noncomputable def key (t : ℕ) (s : Sig Θ) : RK :=
  toLex (nDisc s, toLex (exh t s, toLex (nStop s, toLex (s.length, wcode s))))

theorem nDisc_append (s l : Sig Θ) : nDisc (s ++ l) = nDisc s + nDisc l := by
  simp [nDisc, List.filter_append]

theorem nStop_append (s l : Sig Θ) : nStop (s ++ l) = nStop s + nStop l := by
  simp [nStop, List.filter_append]

theorem exh_mono (t : ℕ) (s l : Sig Θ) : exh t s ≤ exh t (s ++ l) := by
  unfold exh
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso
    obtain ⟨ht, σ, hσ⟩ := h1
    exact h2 ⟨ht, σ, List.mem_append_left _ hσ⟩
  · exact Nat.zero_le _
  · exact le_refl _

theorem exh_le_one (t : ℕ) (s : Sig Θ) : exh t s ≤ 1 := by
  unfold exh; split_ifs <;> omega

theorem key_lt_of (t t' : ℕ) (s s' : Sig Θ) (h1 : nDisc s ≤ nDisc s') (h2 : exh t s ≤ exh t' s')
    (h3 : nStop s ≤ nStop s') (h4 : s.length < s'.length) : key t s < key t' s' := by
  unfold key
  rcases h1.lt_or_eq with h1 | h1
  · rw [Prod.Lex.toLex_lt_toLex]; left; exact h1
  · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h1, ?_⟩
    rcases h2.lt_or_eq with h2 | h2
    · rw [Prod.Lex.toLex_lt_toLex]; left; exact h2
    · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h2, ?_⟩
      rcases h3.lt_or_eq with h3 | h3
      · rw [Prod.Lex.toLex_lt_toLex]; left; exact h3
      · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h3, ?_⟩
        rw [Prod.Lex.toLex_lt_toLex]; left; exact h4

/-- the rank -/
noncomputable def rank (Θ : Type u) [Fintype Θ] [DecidableEq Θ] : GenRank Θ RK where
  κ' := key
  inj t t' s s' h := by
    have h2 := congrArg (fun x => (ofLex (ofLex (ofLex (ofLex (ofLex x).2).2).2).2)) h
    simp only [key, ofLex_toLex] at h2
    exact wcode_inj h2
  mono t s l hl := key_lt_of t t s (s ++ l) (by rw [nDisc_append]; omega) (exh_mono t s l)
    (by rw [nStop_append]; omega) (by simp only [List.length_append]; have := List.length_pos_iff.2 hl; omega)
  share t t' s hs := by
    have hexh : ∀ t, exh t s = 0 := by
      intro t
      unfold exh
      rw [if_neg]
      rintro ⟨ht, σ, hσ⟩
      have := hs _ hσ
      simp at this; omega
    simp only [key, hexh]

end Unb

end SelectiveDisclosure


/-! Bridging beliefs: along a segment of beliefs, the interval `[u̲, ū]` of sender payoffs from
receiver best replies sweeps every intermediate value. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Bridge

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem astar_ne [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => E.recvPayoff π a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩

theorem uLow_le_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    E.uLow π ≤ c ↔ ∃ a ∈ E.Astar π, E.us a ≤ c := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := ((Set.toFinite _).image _).isClosed.csInf_mem
      ((astar_ne E π).image E.us) ((Set.toFinite _).image _).bddBelow
    exact ⟨a, ha, by unfold Environment.uLow at h; rw [he]; exact h⟩
  · rintro ⟨a, ha, hc⟩
    exact (csInf_le ((Set.toFinite _).image _).bddBelow ⟨a, ha, rfl⟩).trans hc

theorem le_uBar_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    c ≤ E.uBar π ↔ ∃ a ∈ E.Astar π, c ≤ E.us a := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := ((Set.toFinite _).image _).isClosed.csSup_mem
      ((astar_ne E π).image E.us) ((Set.toFinite _).image _).bddAbove
    exact ⟨a, ha, by unfold Environment.uBar at h; rw [he]; exact h⟩
  · rintro ⟨a, ha, hc⟩
    exact hc.trans (le_csSup ((Set.toFinite _).image _).bddAbove ⟨a, ha, rfl⟩)

theorem uLow_le_uBar [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : E.uLow π ≤ E.uBar π := by
  obtain ⟨a, ha⟩ := astar_ne E π
  exact (csInf_le ((Set.toFinite _).image _).bddBelow ⟨a, ha, rfl⟩).trans
    (le_csSup ((Set.toFinite _).image _).bddAbove ⟨a, ha, rfl⟩)

theorem continuous_recvPayoff (E : Environment Θ A) (a : A) :
    Continuous fun π : Θ → ℝ => E.recvPayoff π a := by
  unfold Environment.recvPayoff
  exact continuous_finsetSum _ fun θ _ => (continuous_apply θ).mul continuous_const

theorem isClosed_astar (E : Environment Θ A) (a : A) :
    IsClosed {π : Θ → ℝ | a ∈ E.Astar π} := by
  have : {π : Θ → ℝ | a ∈ E.Astar π} =
      ⋂ a', {π : Θ → ℝ | E.recvPayoff π a' ≤ E.recvPayoff π a} := by
    ext π; simp [Environment.Astar]
  rw [this]
  exact isClosed_iInter fun a' => isClosed_le (continuous_recvPayoff E a')
    (continuous_recvPayoff E a)

theorem isClosed_uLow_le [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Θ → ℝ | E.uLow π ≤ c} := by
  have : {π : Θ → ℝ | E.uLow π ≤ c} =
      ⋃ a ∈ (Finset.univ.filter fun a => E.us a ≤ c), {π : Θ → ℝ | a ∈ E.Astar π} := by
    ext π
    simp only [Set.mem_setOf_eq, uLow_le_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a

theorem isClosed_le_uBar [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Θ → ℝ | c ≤ E.uBar π} := by
  have : {π : Θ → ℝ | c ≤ E.uBar π} =
      ⋃ a ∈ (Finset.univ.filter fun a => c ≤ E.us a), {π : Θ → ℝ | a ∈ E.Astar π} := by
    ext π
    simp only [Set.mem_setOf_eq, le_uBar_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a

/-- **Bridging belief.** If the worst best-reply payoff at `μ₁` is at most `v` and the best
best-reply payoff at `μ₂` is at least `v`, some belief on the segment `[μ₁, μ₂]` has
`u̲(μ) ≤ v ≤ ū(μ)`. -/
theorem bridge [Nonempty A] (E : Environment Θ A) (μ₁ μ₂ : Θ → ℝ) (v : ℝ)
    (h₁ : E.uLow μ₁ ≤ v) (h₂ : v ≤ E.uBar μ₂) :
    ∃ μ ∈ segment ℝ μ₁ μ₂, E.uLow μ ≤ v ∧ v ≤ E.uBar μ := by
  set f : ℝ → (Θ → ℝ) := fun l => (1 - l) • μ₁ + l • μ₂ with hf
  have hfc : Continuous f := by
    rw [hf]; fun_prop
  set L := {l : ℝ | E.uLow (f l) ≤ v}
  set U := {l : ℝ | v ≤ E.uBar (f l)}
  have hL : IsClosed L := (isClosed_uLow_le E v).preimage hfc
  have hU : IsClosed U := (isClosed_le_uBar E v).preimage hfc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ L ∪ U := by
    intro l _
    by_cases h : E.uLow (f l) ≤ v
    · exact Or.inl h
    · exact Or.inr ((not_le.1 h).le.trans (uLow_le_uBar E _))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ L :=
    ⟨⟨le_refl _, zero_le_one⟩, by
      show E.uLow (f 0) ≤ v
      simp only [hf, sub_zero, one_smul, zero_smul, add_zero]; exact h₁⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U :=
    ⟨⟨zero_le_one, le_refl _⟩, by
      show v ≤ E.uBar (f 1)
      simp only [hf, sub_self, zero_smul, one_smul, zero_add]; exact h₂⟩
  obtain ⟨l, hl, hlL, hlU⟩ :=
    (isPreconnected_closed_iff.1 isPreconnected_Icc) L U hL hU hcov ⟨0, h0⟩ ⟨1, h1⟩
  refine ⟨f l, ⟨1 - l, l, by linarith [hl.2], hl.1, by ring, rfl⟩, hlL, hlU⟩

end Bridge

end SelectiveDisclosure


/-! Core objects of the existence construction: consistent states, the revealing experiment,
designed values of off-path information sets, designated (skeptical) experiments. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]

example : WellFoundedLT (RK.{u}) := inferInstance

/-- the states giving every pair of `h` positive probability -/
noncomputable def St (h : Hist Θ) : Finset Θ := by
  classical exact Finset.univ.filter fun θ => ∀ x ∈ h, x.1 θ x.2 ≠ 0

theorem mem_St {h : Hist Θ} {θ : Θ} : θ ∈ St h ↔ ∀ x ∈ h, x.1 θ x.2 ≠ 0 := by
  classical simp [St]

/-- `h` reveals the state -/
def Revealed (h : Hist Θ) : Prop := ∃ θ, St h = {θ}

/-- the code of a state as an outcome (`≥ 3`) -/
noncomputable def code (θ : Θ) : ℕ := (Fintype.equivFin Θ θ : ℕ) + 3

theorem code_inj : Function.Injective (code (Θ := Θ)) := by
  intro a b h
  unfold code at h
  have : (Fintype.equivFin Θ a : ℕ) = Fintype.equivFin Θ b := by omega
  exact (Fintype.equivFin Θ).injective (Fin.ext this)

theorem three_le_code (θ : Θ) : 3 ≤ code θ := by unfold code; omega

/-- the fully revealing experiment -/
noncomputable def revE : Experiment Θ := fun θ => PMF.pure (code θ)

theorem revE_ne {θ : Θ} {s : ℕ} (h : revE θ s ≠ 0) : s = code θ := by
  simpa [revE, PMF.pure_apply] using h

theorem St_append_revE (h : Hist Θ) (s : ℕ) :
    St (h ++ [(revE, s)]) ⊆ {θ | code θ = s}.toFinset := by
  intro θ hθ
  rw [mem_St] at hθ
  have := hθ (revE, s) (by simp)
  simp only [Set.mem_toFinset, Set.mem_setOf_eq]
  exact (revE_ne this).symm

theorem St_mono {h h' : Hist Θ} (hsub : ∀ x ∈ h, x ∈ h') : St h' ⊆ St h := by
  intro θ hθ
  rw [mem_St] at hθ ⊢
  exact fun x hx => hθ x (hsub x hx)

/-! ### Designed values of off-path information sets -/

variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ)

/-- a belief supported in a finite set of states -/
def SuppIn (S : Finset Θ) (μ : Θ → ℝ) : Prop := μ ∈ stdSimplex ℝ Θ ∧ ∀ θ, μ θ ≠ 0 → θ ∈ S

/-- case 1: every belief supported on the consistent states makes the receiver's worst reply
strictly better than `v` for the sender -/
def Case1 (v : ℝ) (S : Finset Θ) : Prop := ∀ μ, SuppIn S μ → v < E.uLow μ

/-- case 2: every such belief makes even the best reply strictly worse than `v` -/
def Case2 (v : ℝ) (S : Finset Θ) : Prop := ∀ μ, SuppIn S μ → E.uBar μ < v

/-- the off-path threshold of a history with initial pair `x'` -/
noncomputable def vOf (h : Hist Θ) : ℝ := match h with
  | [] => 0
  | x :: _ => v0 x

open Classical in
/-- designed value of an off-path information set `h` (initial pair first, `h ≠ [x']`) -/
noncomputable def Rt (h : Hist Θ) : ℝ :=
  if h.length = 1 then vOf v0 h
  else if hne : (St h).Nonempty then
    (if Case1 E (vOf v0 h) (St h) then (St h).inf' hne E.uState else vOf v0 h)
  else vOf v0 h

open Classical in
/-- the state minimizing `u(θ)` among the consistent states -/
noncomputable def thStar (h : Hist Θ) : Θ :=
  if hne : (St h).Nonempty then Classical.choose ((St h).exists_min_image E.uState hne)
  else E.prior.support_nonempty.choose

theorem thStar_spec (h : Hist Θ) (hne : (St h).Nonempty) :
    thStar E h ∈ St h ∧ ∀ θ ∈ St h, E.uState (thStar E h) ≤ E.uState θ := by
  unfold thStar
  rw [dif_pos hne]
  exact Classical.choose_spec ((St h).exists_min_image E.uState hne)

/-! ### Designated experiments -/

/-- a two-outcome experiment: outcome `1` with probability `r`, outcome `2` otherwise -/
noncomputable def bern (r : ℝ) : PMF ℕ :=
  (PMF.bernoulli (Real.toNNReal (min (max r 0) 1))
    (by rw [Real.toNNReal_le_one]; exact min_le_right _ _)).map fun b => cond b 1 2

theorem bern_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : bern r 1 = ENNReal.ofReal r := by
  unfold bern
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.bernoulli_apply, max_eq_left h0, min_eq_left h1, ENNReal.ofReal]

theorem bern_two {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : bern r 2 = ENNReal.ofReal (1 - r) := by
  unfold bern
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [cond_true, cond_false, PMF.bernoulli_apply, max_eq_left h0, min_eq_left h1]
  simp only [show (2 : ℕ) ≠ 1 by omega, if_false, if_true, zero_add]
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
  rfl

theorem bern_other {r : ℝ} {s : ℕ} (h1 : s ≠ 1) (h2 : s ≠ 2) : bern r s = 0 := by
  unfold bern
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [cond_true, cond_false]
  rw [if_neg h1, if_neg h2, add_zero]

open Classical in
/-- a bridging belief: supported on `S`, with `u̲ ≤ v ≤ ū` (if one exists) -/
noncomputable def muB (v : ℝ) (S : Finset Θ) : Θ → ℝ :=
  if hex : ∃ μ, SuppIn S μ ∧ E.uLow μ ≤ v ∧ v ≤ E.uBar μ then Classical.choose hex
  else fun _ => 0

/-- the minimal naive likelihood among the consistent states -/
noncomputable def Lmin (h : Hist Θ) : ℝ :=
  if hne : (St h).Nonempty then (St h).inf' hne (naiveLik E h) else 1

open Classical in
/-- the designated (skeptical) experiment after the off-path history `h` -/
noncomputable def zexp (h : Hist Θ) : Experiment Θ :=
  if Case1 E (vOf v0 h) (St h) then fun θ => PMF.pure (if θ = thStar E h then 1 else 2)
  else fun θ => bern (if θ ∈ St h then muB E (vOf v0 h) (St h) θ * Lmin E h / naiveLik E h θ
    else 0)

end Unb

end SelectiveDisclosure


/-! Bounded support: the rank on refined deviation signatures
`(#disclosure deviations, d, cθ, #stop deviations, exhausted?, f, c3, length, well-order code)`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR

variable {Θ : Type u} [Fintype Θ] [DecidableEq Θ]

/-- is the entry a disclosure deviation -/
def isDisc : ℕ × SAct Θ → Bool
  | (_, SAct.disc _) => true
  | _ => false

/-- is the entry a stop deviation -/
def isStop : ℕ × SAct Θ → Bool
  | (_, SAct.stop) => true
  | _ => false

/-- number of disclosure deviations -/
def nDisc (s : Sig Θ) : ℕ := (s.filter isDisc).length

/-- number of stop deviations -/
def nStop (s : Sig Θ) : ℕ := (s.filter isStop).length

open Classical in
/-- the designated tail: the last two entries are a revealing deviation and a disclosure deviation;
returns the outcome of the revealing experiment -/
noncomputable def desTail (rev : Experiment Θ) (s : Sig Θ) : Option ℕ :=
  match s.reverse with
  | (_, SAct.disc _) :: (_, SAct.exp σ o) :: _ => if σ = rev then some o else none
  | _ => none

open Classical in
/-- the signature deviates at the last experiment slot `t ≥ 1` of type `t` -/
noncomputable def exh (t : ℕ) (s : Sig Θ) : ℕ :=
  if 1 ≤ t ∧ ∃ σ o, (t, SAct.exp σ o) ∈ s then 1 else 0

/-- the experiment of the first slot-`t` experiment entry -/
def firstExp (t : ℕ) : Sig Θ → Option (Experiment Θ)
  | [] => none
  | (k, SAct.exp σ _) :: r => if k = t then some σ else firstExp t r
  | _ :: r => firstExp t r

open Classical in
/-- among exhausted signatures, those whose last-slot experiment is not the revealing one -/
noncomputable def fl (rev : Experiment Θ) (t : ℕ) (s : Sig Θ) : ℕ :=
  if exh t s = 1 ∧ firstExp t s ≠ some rev then 1 else 0

open Classical in
/-- the type component: only for signatures with a deviation after the initial pair -/
noncomputable def c3 (N t : ℕ) (s : Sig Θ) : ℕ :=
  if ∃ e ∈ s, e.1 ≠ 0 then N - t else 0

/-- the designated head signatures: an initial deviation followed by the revealing experiment
at slot `1` -/
def desHead (rev : Experiment Θ) (s : Sig Θ) : Prop :=
  ∃ σ0 o0 o, s = [(0, SAct.exp σ0 o0), (1, SAct.exp rev o)]

open Classical in
/-- well-order code of signatures, designated head signatures first -/
noncomputable def wcode (rev : Experiment Θ) (s : Sig Θ) : Ordinal.{u} :=
  if desHead rev s then Ordinal.typein (@WellOrderingRel (Sig Θ)) s
  else Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s

theorem typein_inj' : Function.Injective (Ordinal.typein (@WellOrderingRel (Sig Θ))) := fun a b h =>
  (Function.Embedding.apply_eq_iff_eq (Ordinal.typein WellOrderingRel).toEmbedding a b).mp h

theorem wcode_inj (rev : Experiment Θ) : Function.Injective (wcode (Θ := Θ) rev) := by
  intro a b h
  unfold wcode at h
  have hlt : ∀ s s' : Sig Θ, Ordinal.typein (@WellOrderingRel (Sig Θ)) s ≠
      Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s' := by
    intro s s' he
    have h1 := Ordinal.typein_lt_type (@WellOrderingRel (Sig Θ)) s
    have h2 : Ordinal.type (@WellOrderingRel (Sig Θ)) ≤
        Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s' :=
      le_self_add
    rw [← he] at h2
    exact absurd h1 (not_lt.2 h2)
  split_ifs at h with ha hb hb
  · exact typein_inj' h
  · exact absurd h (hlt a b)
  · exact absurd h.symm (hlt b a)
  · exact typein_inj' (add_left_cancel h)

/-- the rank key -/
abbrev RK := Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Ordinal.{u}))))))))

/-- the components -/
noncomputable def dd (rev : Experiment Θ) (s : Sig Θ) : ℕ := if desTail rev s = none then 1 else 0

noncomputable def cth (rev : Experiment Θ) (rk : ℕ → ℕ) (s : Sig Θ) : ℕ :=
  match desTail rev s with
  | none => 0
  | some o => rk o

noncomputable def key (rev : Experiment Θ) (rk : ℕ → ℕ) (N t : ℕ) (s : Sig Θ) : RK :=
  toLex (nDisc s, toLex (dd rev s, toLex (cth rev rk s, toLex (nStop s, toLex (exh t s,
    toLex (fl rev t s, toLex (c3 N t s, toLex (s.length, wcode rev s))))))))

theorem nDisc_append (s l : Sig Θ) : nDisc (s ++ l) = nDisc s + nDisc l := by
  simp [nDisc, List.filter_append]

theorem nStop_append (s l : Sig Θ) : nStop (s ++ l) = nStop s + nStop l := by
  simp [nStop, List.filter_append]

/-- a nonempty extension without disclosure entries is not designated -/
theorem desTail_append_none (rev : Experiment Θ) (s l : Sig Θ) (hl : l ≠ []) (hd : nDisc l = 0) :
    desTail rev (s ++ l) = none := by
  obtain ⟨a, r, hr⟩ : ∃ a r, l.reverse = a :: r := by
    cases h : l.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hl
    | cons a r => exact ⟨a, r, rfl⟩
  have ha : a ∈ l := by rw [← List.mem_reverse, hr]; simp
  have hna : isDisc a = false := by
    by_contra hc
    have : 0 < nDisc l := by
      unfold nDisc
      exact List.length_pos_of_mem (List.mem_filter.2 ⟨ha, by simpa using hc⟩)
    omega
  unfold desTail
  rw [List.reverse_append, hr]
  obtain ⟨k, act⟩ := a
  cases act with
  | exp σ o => rfl
  | stop => rfl
  | disc D => simp [isDisc] at hna

theorem exh_mono (t : ℕ) (s l : Sig Θ) : exh t s ≤ exh t (s ++ l) := by
  unfold exh
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso
    obtain ⟨ht, σ, o, hσ⟩ := h1
    exact h2 ⟨ht, σ, o, List.mem_append_left _ hσ⟩
  · exact Nat.zero_le _
  · exact le_refl _

theorem firstExp_append (t : ℕ) (s l : Sig Θ) (h : firstExp t s ≠ none) :
    firstExp t (s ++ l) = firstExp t s := by
  induction s with
  | nil => simp [firstExp] at h
  | cons a r ih =>
    match a with
    | (k, SAct.exp σ o) =>
      simp only [List.cons_append, firstExp] at h ⊢
      split_ifs with hk
      · rfl
      · rw [if_neg hk] at h; exact ih h
    | (k, SAct.stop) => simp only [List.cons_append, firstExp] at h ⊢; exact ih h
    | (k, SAct.disc D) => simp only [List.cons_append, firstExp] at h ⊢; exact ih h

theorem firstExp_of_mem (t : ℕ) (s : Sig Θ) (σ : Experiment Θ) (o : ℕ)
    (h : (t, SAct.exp σ o) ∈ s) : firstExp t s ≠ none := by
  induction s with
  | nil => simp at h
  | cons a r ih =>
    obtain ⟨k, act⟩ := a
    rcases List.mem_cons.1 h with h1 | h1
    · rw [← h1]; simp [firstExp]
    · cases act with
      | exp σ' o' =>
        simp only [firstExp]
        split_ifs with hk
        · simp
        · exact ih h1
      | stop => simp only [firstExp]; exact ih h1
      | disc D => simp only [firstExp]; exact ih h1

theorem exh_le_one (t : ℕ) (s : Sig Θ) : exh t s ≤ 1 := by
  unfold exh; split_ifs <;> omega

theorem fl_eq_of_exh (rev : Experiment Θ) (t : ℕ) (s l : Sig Θ) (h : exh t s = 1) :
    fl rev t (s ++ l) = fl rev t s := by
  have h' : exh t (s ++ l) = 1 := le_antisymm (exh_le_one _ _) (h ▸ exh_mono t s l)
  have hne : firstExp t s ≠ none := by
    unfold exh at h
    split_ifs at h with hc
    · obtain ⟨_, σ, o, hm⟩ := hc; exact firstExp_of_mem t s σ o hm
  unfold fl
  rw [h, h', firstExp_append t s l hne]

theorem fl_zero_of_exh (rev : Experiment Θ) (t : ℕ) (s : Sig Θ) (h : exh t s = 0) :
    fl rev t s = 0 := by
  unfold fl; rw [if_neg]; rw [h]; simp

theorem c3_mono (N t : ℕ) (s l : Sig Θ) : c3 N t s ≤ c3 N t (s ++ l) := by
  unfold c3
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso; obtain ⟨e, he, he0⟩ := h1; exact h2 ⟨e, List.mem_append_left _ he, he0⟩
  · exact Nat.zero_le _
  · exact le_refl _

theorem key_mono (rev : Experiment Θ) (rk : ℕ → ℕ) (N t : ℕ) (s l : Sig Θ) (hl : l ≠ []) :
    key rev rk N t s < key rev rk N t (s ++ l) := by
  unfold key
  rw [nDisc_append]
  rcases Nat.eq_zero_or_pos (nDisc l) with hd | hd
  · rw [hd, add_zero, Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
    have hdt := desTail_append_none rev s l hl hd
    have hdd : dd rev (s ++ l) = 1 := by unfold dd; rw [if_pos hdt]
    by_cases hs : desTail rev s = none
    · have hdd' : dd rev s = 1 := by unfold dd; rw [if_pos hs]
      have hc : cth rev rk s = 0 := by unfold cth; rw [hs]
      have hc' : cth rev rk (s ++ l) = 0 := by unfold cth; rw [hdt]
      rw [hdd, hdd', hc, hc', Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
      rw [nStop_append]
      rcases Nat.eq_zero_or_pos (nStop l) with hst | hst
      · rw [hst, add_zero, Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
        rcases (exh_mono t s l).lt_or_eq with he | he
        · rw [Prod.Lex.toLex_lt_toLex]; left; exact he
        · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨he, ?_⟩
          have hfl : fl rev t (s ++ l) = fl rev t s := by
            rcases Nat.eq_zero_or_pos (exh t s) with h0 | h0
            · rw [fl_zero_of_exh rev t s h0, fl_zero_of_exh rev t _ (he ▸ h0)]
            · exact fl_eq_of_exh rev t s l (le_antisymm (exh_le_one _ _) h0)
          rw [hfl, Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
          rcases (c3_mono N t s l).lt_or_eq with hc3 | hc3
          · rw [Prod.Lex.toLex_lt_toLex]; left; exact hc3
          · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨hc3, ?_⟩
            rw [Prod.Lex.toLex_lt_toLex]; left
            simp only [List.length_append]; have := List.length_pos_iff.2 hl; omega
      · rw [Prod.Lex.toLex_lt_toLex]; left; omega
    · have hdd' : dd rev s = 0 := by unfold dd; rw [if_neg hs]
      rw [hdd, hdd', Prod.Lex.toLex_lt_toLex]; left; omega
  · rw [Prod.Lex.toLex_lt_toLex]; left; omega

theorem key_inj (rev : Experiment Θ) (rk : ℕ → ℕ) (N t t' : ℕ) (s s' : Sig Θ)
    (h : key rev rk N t s = key rev rk N t' s') : s = s' := by
  have h2 := congrArg (fun x => (ofLex (ofLex (ofLex (ofLex (ofLex (ofLex (ofLex (ofLex
    x).2).2).2).2).2).2).2).2) h
  simp only [key, ofLex_toLex] at h2
  exact wcode_inj rev h2

theorem key_share (rev : Experiment Θ) (rk : ℕ → ℕ) (N t t' : ℕ) (s : Sig Θ)
    (hs : ∀ e ∈ s, e.1 = 0) : key rev rk N t s = key rev rk N t' s := by
  have hexh : ∀ t, exh t s = 0 := by
    intro t
    unfold exh
    rw [if_neg]
    rintro ⟨ht, σ, o, hσ⟩
    have := hs _ hσ
    simp at this; omega
  have hc3 : ∀ t, c3 N t s = 0 := by
    intro t; unfold c3; rw [if_neg]; rintro ⟨e, he, h0⟩; exact h0 (hs e he)
  simp only [key, hexh, hc3, fl_zero_of_exh rev _ s (hexh _)]

/-- the rank -/
noncomputable def rank (rev : Experiment Θ) (rk : ℕ → ℕ) (N : ℕ) : GenRank Θ RK where
  κ' := key rev rk N
  inj t t' s s' h := key_inj rev rk N t t' s s' h
  mono t s l hl := key_mono rev rk N t s l hl
  share t t' s hs := key_share rev rk N t t' s hs

end Bnd

end SelectiveDisclosure


/-! The distribution of the receiver's posterior is Bayes plausible; PEBE payoffs are at most `V̄`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### Discrete integrals -/

theorem measurable_indicator_countable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} (hS : S.Countable) (f : α → ℝ) :
    Measurable (S.indicator f) := by
  intro U _
  by_cases h0 : (0 : ℝ) ∈ U
  · have : S.indicator f ⁻¹' U = (S ∩ (S.indicator f ⁻¹' U)) ∪ Sᶜ := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, Set.indicator_of_notMem hx, h0]
    rw [this]
    exact ((hS.mono Set.inter_subset_left).measurableSet).union hS.measurableSet.compl
  · have : S.indicator f ⁻¹' U ⊆ S := by
      intro x hx
      by_contra hxs
      simp only [Set.mem_preimage, Set.indicator_of_notMem hxs] at hx
      exact h0 hx
    exact (hS.mono this).measurableSet

theorem integrable_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : PMF α) {f : α → ℝ} (hf : Bdd f) : Integrable f q.toMeasure := by
  obtain ⟨C, hC⟩ := hf
  have hae : f =ᵐ[q.toMeasure] q.support.indicator f := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := q.supportᶜ) ?_ ?_
    · intro x hx
      by_contra hxs
      simp only [Set.mem_compl_iff, not_not] at hxs
      exact hx (by rw [Set.indicator_of_mem hxs])
    · rw [PMF.toMeasure_apply_eq_zero_iff q q.support_countable.measurableSet.compl]
      exact disjoint_compl_right
  have hm : AEStronglyMeasurable f q.toMeasure :=
    ⟨_, (measurable_indicator_countable q.support_countable f).stronglyMeasurable, hae⟩
  exact Integrable.of_bound hm C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem integral_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : PMF α) {f : α → ℝ} (hf : Bdd f) : ∫ a, f a ∂q.toMeasure = expect q f := by
  rw [PMF.integral_eq_tsum q f (integrable_pmf q hf)]
  rfl

/-! ### Receiver best replies -/

variable (E : Environment Θ A)

theorem astar_nonempty [Nonempty A] (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (E.recvPayoff π) Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩

theorem us_le_uBar {π : Θ → ℝ} {a : A} (ha : a ∈ E.Astar π) : E.us a ≤ E.uBar π :=
  le_csSup ((Set.toFinite _).image _ |>.bddAbove) ⟨a, ha, rfl⟩

theorem uBar_mem [Nonempty A] (π : Θ → ℝ) : ∃ a ∈ E.Astar π, E.us a = E.uBar π := by
  have hne : (E.us '' E.Astar π).Nonempty := (astar_nonempty E π).image _
  obtain ⟨a, ha, h⟩ := hne.csSup_mem ((Set.toFinite _).image E.us)
  exact ⟨a, ha, h⟩

/-- the bound `Σ_a |uˢ(a)|` on sender payoffs -/
noncomputable def usBound : ℝ := ∑ a, |E.us a|

theorem abs_us_le (a : A) : |E.us a| ≤ usBound E :=
  Finset.single_le_sum (f := fun a => |E.us a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)

theorem abs_uBar_le [Nonempty A] (π : Θ → ℝ) : |E.uBar π| ≤ usBound E := by
  obtain ⟨a, _, ha⟩ := uBar_mem E π; rw [← ha]; exact abs_us_le E a

theorem abs_recvValue_le (α : ReceiverStrategy Θ A) (h : Hist Θ) :
    |recvValue E α h| ≤ usBound E := by
  unfold recvValue usBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have : (α h a).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  nlinarith [abs_nonneg (E.us a)]

theorem bdd_recvValue (α : ReceiverStrategy Θ A) : Bdd (recvValue E α) :=
  ⟨_, abs_recvValue_le E α⟩

theorem pmf_fintype_sum_toReal {Z : Type*} [Fintype Z] (q : PMF Z) : ∑ z, (q z).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top q z)]
  have : ∑ z, q z = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional Z)]; exact q.tsum_coe
  rw [this, ENNReal.toReal_one]

theorem recvValue_le_uBar (α : ReceiverStrategy Θ A) (h : Hist Θ) (π : Θ → ℝ)
    (hα : ∀ a, α h a ≠ 0 → a ∈ E.Astar π) : recvValue E α h ≤ E.uBar π := by
  unfold recvValue
  calc ∑ a, (α h a).toReal * E.us a ≤ ∑ a, (α h a).toReal * E.uBar π := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left (us_le_uBar E (hα a ha)) ENNReal.toReal_nonneg
    _ = E.uBar π := by rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]

theorem uLow_le_recvValue [Nonempty A] (α : ReceiverStrategy Θ A) (h : Hist Θ) (π : Θ → ℝ)
    (hα : ∀ a, α h a ≠ 0 → a ∈ E.Astar π) : E.uLow π ≤ recvValue E α h := by
  unfold recvValue
  calc E.uLow π = ∑ a, (α h a).toReal * E.uLow π := by
        rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]
    _ ≤ ∑ a, (α h a).toReal * E.us a := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left
            (csInf_le ((Set.toFinite _).image _ |>.bddBelow) ⟨a, hα a ha, rfl⟩)
            ENNReal.toReal_nonneg

/-! ### The law of the receiver's information set -/

/-- The law of the receiver's information set. -/
noncomputable def recvMarg (p : PMF ℕ) (σs : SenderStrategy Θ) : PMF (Hist Θ) :=
  E.prior.bind fun θ => p.bind fun t => σs.recvLaw θ t

theorem senderPayoff_eq (p : PMF ℕ) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) :
    senderPayoff E p σs α = expect (recvMarg E p σs) (recvValue E α) := by
  unfold recvMarg
  rw [expect_bind _ _ (bdd_recvValue E α), expect_fintype]
  unfold senderPayoff Environment.π0
  congr 1; ext θ; congr 1
  rw [expect_bind _ _ (bdd_recvValue E α)]
  rfl

theorem recvMarg_apply (p : PMF ℕ) (σs : SenderStrategy Θ) (h : Hist Θ) :
    recvMarg E p σs h = ∑ θ, E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  unfold recvMarg
  rw [PMF.bind_apply, tsum_fintype]
  rfl

variable {E} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}

theorem recvInfo_nonempty_of_marg (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {h : Hist Θ}
    (hh : recvMarg E p σs h ≠ 0) : (recvInfo p h).Nonempty := by
  rw [recvMarg_apply] at hh
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  rw [← nu_recv_theta hν hind h θ] at hθ
  by_contra hc
  rw [Set.not_nonempty_iff_eq_empty] at hc
  rw [hc, Set.empty_inter, hν.empty _ subset_rfl (feasible_nonempty E p)] at hθ
  exact hθ rfl

theorem recvBelief_simplex (hν : IsCPS p ν) {h : Hist Θ} (hR : (recvInfo p h).Nonempty) :
    recvBelief ν p h ∈ stdSimplex ℝ Θ := by
  have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  refine ⟨fun θ => ENNReal.toReal_nonneg, ?_⟩
  unfold recvBelief
  rw [← ENNReal.toReal_sum (fun θ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    (cps_le_one hν hRs hR _))]
  simp only [← cpsM_apply hν hRs hR]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
    fun P h1 h2 => hij (h1.symm.trans h2)) (fun _ _ => mset _)]
  have : (⋃ θ ∈ (Finset.univ : Finset Θ), {P : Play Θ | P.θ = θ}) = Set.univ := by
    ext P; simp
  rw [this, cpsM_apply, hν.univ _ hRs hR, ENNReal.toReal_one]

theorem prior_simplex (E : Environment Θ A) : E.π0 ∈ stdSimplex ℝ Θ :=
  ⟨fun θ => ENNReal.toReal_nonneg, by unfold Environment.π0; exact pmf_fintype_sum_toReal _⟩

/-- the receiver's posterior as a point of the simplex (the prior off the reachable sets) -/
noncomputable def post (E : Environment Θ A) (hν : IsCPS p ν) (h : Hist Θ) : Belief Θ := by
  classical
  exact if hR : (recvInfo p h).Nonempty then ⟨recvBelief ν p h, recvBelief_simplex hν hR⟩
    else ⟨E.π0, prior_simplex E⟩

theorem post_eq (hν : IsCPS p ν) {h : Hist Θ} (hR : (recvInfo p h).Nonempty) :
    (post E hν h : Θ → ℝ) = recvBelief ν p h := by
  unfold post; rw [dif_pos hR]; rfl

/-- Bayes rule in real numbers: `μ(θ | h) · P(h) = P(θ, h)`. -/
theorem post_mul_marg (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) (θ : Θ) :
    (post E hν h : Θ → ℝ) θ * (recvMarg E p σs h).toReal =
      (E.prior θ * ∑' t, p t * σs.recvLaw θ t h).toReal := by
  by_cases hm : recvMarg E p σs h = 0
  · rw [hm, ENNReal.toReal_zero, mul_zero]
    rw [recvMarg_apply, Finset.sum_eq_zero_iff] at hm
    rw [hm θ (Finset.mem_univ _), ENNReal.toReal_zero]
  · have hR := recvInfo_nonempty_of_marg hν hind hm
    rw [post_eq hν hR]
    unfold recvBelief
    rw [← ENNReal.toReal_mul, recvMarg_apply, ← nu_recv hν hind h, recv_bayes hν hind h hR θ]

theorem bayesPlausible_post (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (θ : Θ) :
    expect (recvMarg E p σs) (fun h => (post E hν h : Θ → ℝ) θ) = E.π0 θ := by
  unfold expect
  simp only [mul_comm ((recvMarg E p σs _).toReal), post_mul_marg hν hind]
  rw [← ENNReal.tsum_toReal_eq]
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    rfl
  · intro h
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc ∑' t, p t * σs.recvLaw θ t h ≤ ∑' t, p t * 1 :=
          ENNReal.tsum_le_tsum fun t => by gcongr; exact PMF.coe_le_one _ _
      _ = 1 := by simp

end Infra

end SelectiveDisclosure


/-! Compactness and semicontinuity facts on the space of distributions of beliefs (Lemma 4). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace SelectiveDisclosure

namespace Infra

section General

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X]

/-- `σ ↦ σ(F)` is upper semicontinuous for closed `F` (portmanteau). -/
theorem usc_measure_closed {F : Set X} (hF : IsClosed F) :
    UpperSemicontinuous fun σ : ProbabilityMeasure X => ((σ : Measure X) F).toReal := by
  intro σ y hy
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (L := 𝓝 σ) (μs := id) tendsto_id hF
  have hy0 : 0 < y := lt_of_le_of_lt ENNReal.toReal_nonneg hy
  have h1 : (σ : Measure X) F < ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ F)]
    exact (ENNReal.ofReal_lt_ofReal_iff hy0).2 hy
  have := eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim h1)
  filter_upwards [this] with σ' h
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- `σ ↦ σ(G)` is lower semicontinuous for open `G` (portmanteau). -/
theorem lsc_measure_open {G : Set X} (hG : IsOpen G) :
    LowerSemicontinuous fun σ : ProbabilityMeasure X => (σ : Measure X) G := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro σ
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := 𝓝 σ) (μs := id) tendsto_id hG

theorem integral_const_prob (σ : ProbabilityMeasure X) (c : ℝ) :
    ∫ _x, c ∂(σ : Measure X) = c := by
  simp

/-- The integral of a function with finitely many values and closed superlevel sets is upper
semicontinuous in the measure. -/
theorem usc_integral_finite :
    ∀ (n : ℕ) (f : X → ℝ) (V : Finset ℝ), V.card ≤ n → (∀ x, f x ∈ V) →
      (∀ c, IsClosed {x | c ≤ f x}) →
      UpperSemicontinuous fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X) := by
  intro n
  induction n with
  | zero =>
    intro f V hV hf _
    have : V = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hV)
    have hc : ∀ x, f x = 0 := fun x => by have := hf x; simp_all
    have : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) = fun _ => 0 := by
      funext σ; simp [hc]
    rw [this]; exact upperSemicontinuous_const
  | succ n ih =>
    intro f V hV hf hcl
    by_cases h1 : V.card ≤ 1
    · -- constant function
      have hconst : ∃ c, ∀ x, f x = c := by
        rcases Finset.card_le_one.1 h1 with hle
        by_cases hX : Nonempty X
        · obtain ⟨x0⟩ := hX
          exact ⟨f x0, fun x => hle _ (hf x) _ (hf x0)⟩
        · exact ⟨0, fun x => (hX ⟨x⟩).elim⟩
      obtain ⟨c, hc⟩ := hconst
      have : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) = fun _ => c := by
        funext σ; simp [hc]
      rw [this]; exact upperSemicontinuous_const
    · push_neg at h1
      have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
      set M := V.max' hVne with hM
      set V' := V.erase M with hV'
      have hV'card : V'.card = V.card - 1 := Finset.card_erase_of_mem (V.max'_mem hVne)
      have hV'ne : V'.Nonempty := Finset.card_pos.1 (by omega)
      set M' := V'.max' hV'ne with hM'
      have hM'V : M' ∈ V := Finset.mem_of_mem_erase (V'.max'_mem hV'ne)
      have hM'ne : M' ≠ M := Finset.ne_of_mem_erase (V'.max'_mem hV'ne)
      have hM'le : M' ≤ M := V.le_max' _ hM'V
      have hM'lt : M' < M := lt_of_le_of_ne hM'le hM'ne
      set g : X → ℝ := fun x => min (f x) M' with hg
      set F : Set X := {x | M ≤ f x} with hF
      have hgV : ∀ x, g x ∈ V' := by
        intro x
        by_cases hx : f x = M
        · simp only [hg, hx, min_eq_right hM'le]; exact V'.max'_mem hV'ne
        · have hxV' : f x ∈ V' := Finset.mem_erase.2 ⟨hx, hf x⟩
          have : f x ≤ M' := V'.le_max' _ hxV'
          simp only [hg, min_eq_left this]; exact hxV'
      have hgcl : ∀ c, IsClosed {x | c ≤ g x} := by
        intro c
        have : {x | c ≤ g x} = {x | c ≤ f x} ∩ {_x | c ≤ M'} := by
          ext x; simp [hg, le_min_iff]
        rw [this]
        exact (hcl c).inter (by by_cases hc : c ≤ M' <;> simp [hc])
      have ihg := ih g V' (by omega) hgV hgcl
      have hFcl : IsClosed F := hcl M
      have hdecomp : ∀ x, f x = g x + (M - M') * F.indicator (fun _ => (1 : ℝ)) x := by
        intro x
        by_cases hx : M ≤ f x
        · have hfx : f x = M := le_antisymm (V.le_max' _ (hf x)) hx
          simp [hg, hF, Set.indicator, hx, hfx, min_eq_right hM'le]
        · have hxV' : f x ∈ V' := Finset.mem_erase.2 ⟨fun h => hx h.ge, hf x⟩
          have : f x ≤ M' := V'.le_max' _ hxV'
          simp [hg, hF, Set.indicator, hx, min_eq_left this]
      -- measurability and boundedness
      have hmeas : ∀ (h : X → ℝ), (∀ c, IsClosed {x | c ≤ h x}) → Measurable h := fun h hh =>
        measurable_of_Ici fun c => (hh c).measurableSet
      have hbdd : ∀ (h : X → ℝ) (W : Finset ℝ), (∀ x, h x ∈ W) → ∀ x, ‖h x‖ ≤ ∑ w ∈ W, |w| :=
        fun h W hW x => by
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum (f := fun w => |w|) (fun w _ => abs_nonneg w) (hW x)
      have hint : ∀ σ : ProbabilityMeasure X, Integrable g (σ : Measure X) := fun σ =>
        Integrable.of_bound (hmeas g hgcl).aestronglyMeasurable (∑ w ∈ V', |w|)
          (Eventually.of_forall (hbdd g V' hgV))
      have hintF : ∀ σ : ProbabilityMeasure X,
          Integrable (fun x => (M - M') * F.indicator (fun _ => (1 : ℝ)) x) (σ : Measure X) :=
        fun σ => ((integrable_const (1 : ℝ)).indicator hFcl.measurableSet).const_mul _
      have heq : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) =
          fun σ : ProbabilityMeasure X => (∫ x, g x ∂(σ : Measure X)) + (fun t => (M - M') * t)
            (((σ : Measure X) F).toReal) := by
        funext σ
        simp_rw [hdecomp]
        rw [integral_add (hint σ) (hintF σ), integral_const_mul,
          integral_indicator_const _ hFcl.measurableSet]
        simp [Measure.real]
      rw [heq]
      refine ihg.add ?_
      exact Continuous.comp_upperSemicontinuous (g := fun t : ℝ => (M - M') * t)
        (continuous_const.mul continuous_id) (usc_measure_closed hFcl)
        (fun a b hab => mul_le_mul_of_nonneg_left hab (by linarith))

end General

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

instance compactBelief : CompactSpace (Belief Θ) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ Θ)

theorem continuous_coord (θ : Θ) : Continuous fun π : Belief Θ => (π : Θ → ℝ) θ :=
  (continuous_apply θ).comp continuous_subtype_val

theorem isClosed_astar (E : Environment Θ A) (a : A) :
    IsClosed {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} := by
  have : {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} =
      ⋂ a', {π : Belief Θ | E.recvPayoff (π : Θ → ℝ) a' ≤ E.recvPayoff (π : Θ → ℝ) a} := by
    ext π; simp [Environment.Astar]
  rw [this]
  refine isClosed_iInter fun a' => isClosed_le ?_ ?_ <;>
  · unfold Environment.recvPayoff
    exact continuous_finsetSum _ fun θ _ => (continuous_coord θ).mul continuous_const

theorem le_uBar_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    c ≤ E.uBar π ↔ ∃ a, a ∈ E.Astar π ∧ c ≤ E.us a := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := uBar_mem E π
    exact ⟨a, ha, he ▸ h⟩
  · rintro ⟨a, ha, hc⟩
    exact hc.trans (us_le_uBar E ha)

theorem isClosed_uBar_ge [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Belief Θ | c ≤ E.uBar (π : Θ → ℝ)} := by
  have : {π : Belief Θ | c ≤ E.uBar (π : Θ → ℝ)} =
      ⋃ a ∈ (Finset.univ.filter fun a => c ≤ E.us a),
        {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} := by
    ext π
    simp only [Set.mem_setOf_eq, le_uBar_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a

/-- `σ ↦ E_σ ū` is upper semicontinuous. -/
theorem usc_expUBar [Nonempty A] (E : Environment Θ A) :
    UpperSemicontinuous fun σ : ProbabilityMeasure (Belief Θ) => E.expUBar σ := by
  unfold Environment.expUBar
  refine usc_integral_finite _ (fun π : Belief Θ => E.uBar (π : Θ → ℝ))
    (Finset.univ.image E.us) le_rfl (fun π => ?_) (isClosed_uBar_ge E)
  obtain ⟨a, _, ha⟩ := uBar_mem E (π : Θ → ℝ)
  rw [← ha]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

theorem coord_abs_le (π : Belief Θ) (θ : Θ) : |(π : Θ → ℝ) θ| ≤ 1 := by
  have h0 : 0 ≤ (π : Θ → ℝ) θ := π.2.1 θ
  have h1 : (π : Θ → ℝ) θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- the coordinate as a bounded continuous function -/
noncomputable def coordBCF (θ : Θ) : Belief Θ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    (⟨fun π : Belief Θ => (π : Θ → ℝ) θ, continuous_coord θ⟩ : C(Belief Θ, ℝ)) 2
    (fun (π π' : Belief Θ) => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := coord_abs_le π θ
      have h2 := coord_abs_le π' θ
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])

end Infra

end SelectiveDisclosure


/-! Proposition 1, part 1: every PEBE payoff lies in `[V̲(π₀), V̄(π₀)]`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem expUBar_le_bound [Nonempty A] (E : Environment Θ A)
    (σ : ProbabilityMeasure (Belief Θ)) : E.expUBar σ ≤ usBound E := by
  unfold Environment.expUBar
  have := norm_integral_le_of_norm_le_const (μ := (σ : Measure (Belief Θ)))
    (f := fun π : Belief Θ => E.uBar (π : Θ → ℝ)) (C := usBound E)
    (Filter.Eventually.of_forall fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le E _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem le_Vbar [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ))
    (hσ : E.BayesPlausible σ) : E.expUBar σ ≤ E.Vbar :=
  le_csSup ⟨usBound E, by rintro v ⟨σ', -, rfl⟩; exact expUBar_le_bound E σ'⟩ ⟨σ, hσ, rfl⟩

theorem belief_coord_le (π : Belief Θ) (θ : Θ) : |(π : Θ → ℝ) θ| ≤ 1 := by
  have h0 : 0 ≤ (π : Θ → ℝ) θ := π.2.1 θ
  have h1 : (π : Θ → ℝ) θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- the probability measure of a law of beliefs -/
noncomputable def ofPMF (q : PMF (Belief Θ)) : ProbabilityMeasure (Belief Θ) :=
  ⟨q.toMeasure, inferInstance⟩

theorem expUBar_ofPMF [Nonempty A] (E : Environment Θ A) (q : PMF (Belief Θ)) :
    E.expUBar (ofPMF q) = expect q (fun π => E.uBar (π : Θ → ℝ)) :=
  integral_pmf q ⟨_, fun π => abs_uBar_le E _⟩

theorem bayesPlausible_ofPMF (E : Environment Θ A) (q : PMF (Belief Θ))
    (hq : ∀ θ, expect q (fun π => (π : Θ → ℝ) θ) = E.π0 θ) : E.BayesPlausible (ofPMF q) := by
  intro θ
  have hb : Bdd fun π : Belief Θ => (π : Θ → ℝ) θ := ⟨1, fun π => belief_coord_le π θ⟩
  have := integral_pmf q hb
  unfold ofPMF
  simp only [ProbabilityMeasure.coe_mk]
  rw [this, hq]

theorem payoff_le_Vbar [Nonempty A] {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {α : ReceiverStrategy Θ A} {ν : ConditionalLaw (Play Θ)} (hpebe : IsPEBE E p σs α ν) :
    senderPayoff E p σs α ≤ E.Vbar := by
  have hν := hpebe.1
  have hind := hpebe.2.1
  have hrecv := hpebe.2.2.1
  set M := recvMarg E p σs
  set q : PMF (Belief Θ) := M.map (post E hν)
  have hbu : Bdd fun π : Belief Θ => E.uBar (π : Θ → ℝ) := ⟨_, fun π => abs_uBar_le E _⟩
  calc senderPayoff E p σs α = expect M (recvValue E α) := senderPayoff_eq E p σs α
    _ ≤ expect M (fun h => E.uBar (post E hν h : Θ → ℝ)) := by
        refine expect_mono M (bdd_recvValue E α) ⟨_, fun h => abs_uBar_le E _⟩ fun h hh => ?_
        have hR := recvInfo_nonempty_of_marg hν hind hh
        rw [post_eq hν hR]
        exact recvValue_le_uBar E α h _ (hrecv h hR)
    _ = expect q (fun π => E.uBar (π : Θ → ℝ)) := (expect_map M _ hbu).symm
    _ = E.expUBar (ofPMF q) := (expUBar_ofPMF E q).symm
    _ ≤ E.Vbar := by
        refine le_Vbar E _ (bayesPlausible_ofPMF E q fun θ => ?_)
        rw [expect_map M _ ⟨1, fun π => belief_coord_le π θ⟩]
        exact bayesPlausible_post hν hind θ

/-! ### The full-revelation deviation -/

/-- index of a state -/
noncomputable def idx (θ : Θ) : ℕ := (Fintype.equivFin Θ θ : ℕ)

theorem idx_inj {θ θ' : Θ} (h : idx θ = idx θ') : θ = θ' :=
  (Fintype.equivFin Θ).injective (Fin.ext h)

/-- A fully revealing experiment. -/
noncomputable def expFR (Θ : Type*) [Fintype Θ] [DecidableEq Θ] : Experiment Θ :=
  fun θ => PMF.pure (idx θ)

/-- Reveal the state initially, then do nothing and disclose nothing. -/
noncomputable def stratFR (Θ : Type*) [Fintype Θ] [DecidableEq Θ] : SenderStrategy Θ where
  init := PMF.pure (expFR Θ)
  next := fun _ _ => PMF.pure none
  disclose := fun _ _ => PMF.pure ∅

theorem addRun_stop (σs : SenderStrategy Θ) (hσ : ∀ t h, σs.next t h = PMF.pure none)
    (θ : Θ) (t : ℕ) : ∀ m h, σs.addRun θ t m h = PMF.pure h := by
  intro m
  induction m with
  | zero => intro h; rfl
  | succ m ih => intro h; simp [SenderStrategy.addRun, hσ]

theorem recvLaw_stratFR (θ : Θ) (t : ℕ) :
    (stratFR Θ).recvLaw θ t = PMF.pure [(expFR Θ, idx θ)] := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc
  simp only [addRun_stop (stratFR Θ) (fun _ _ => rfl)]
  simp [stratFR, expFR, disclosed, PMF.pure_map]

/-- Astar at a degenerate belief is a singleton under Assumption 1. -/
theorem astar_single [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1) (θ : Θ) :
    ∃ a, E.Astar (Pi.single θ 1) = {a} := by
  obtain ⟨a, ha⟩ := astar_nonempty E (Pi.single θ 1)
  have hδ : (Pi.single θ 1 : Θ → ℝ) ∈ stdSimplex ℝ Θ := by
    refine ⟨fun θ' => ?_, ?_⟩
    · by_cases h : θ' = θ
      · subst h; simp
      · simp [Pi.single_apply, h]
    · simp
  obtain ⟨π', hπ', hsupp, hA⟩ := hA1 a _ hδ ha
  have : π' = Pi.single θ 1 := by
    have h0 : ∀ θ', θ' ≠ θ → π' θ' = 0 := by
      intro θ' hθ'
      by_contra hc
      have := hsupp θ' hc
      simp [Pi.single_apply, hθ'] at this
    have hs := hπ'.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ)] at hs
    rw [Finset.sum_eq_zero (fun θ' h' => h0 θ' (Finset.ne_of_mem_erase h'))] at hs
    ext θ'
    by_cases h : θ' = θ
    · subst h; simp; linarith
    · simp [Pi.single_apply, h, h0 θ' h]
  exact ⟨a, this ▸ hA⟩

theorem uLow_eq_uBar_of_single [Nonempty A] (E : Environment Θ A) {π : Θ → ℝ} {a : A}
    (h : E.Astar π = {a}) : E.uLow π = E.us a ∧ E.uBar π = E.us a := by
  unfold Environment.uLow Environment.uBar
  rw [h, Set.image_singleton, csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl⟩

theorem payoff_ge_VLow [Nonempty A] {E : Environment Θ A} (hA1 : E.Assumption1) {p : PMF ℕ}
    {σs : SenderStrategy Θ} {α : ReceiverStrategy Θ A} {ν : ConditionalLaw (Play Θ)}
    (hpebe : IsPEBE E p σs α ν) : E.VLow ≤ senderPayoff E p σs α := by
  have hν := hpebe.1
  have hrecv := hpebe.2.2.1
  refine le_trans (le_of_eq ?_) (hpebe.2.2.2.1 (stratFR Θ))
  obtain ⟨t0, ht0⟩ : ∃ t, p t ≠ 0 := by
    obtain ⟨t, ht⟩ := p.support_nonempty; exact ⟨t, (PMF.mem_support_iff _ _).1 ht⟩
  -- the receiver's value at a revealing history
  have hval : ∀ θ, recvValue E α [(expFR Θ, idx θ)] = E.uState θ := by
    intro θ
    set h : Hist Θ := [(expFR Θ, idx θ)]
    have hR : (recvInfo p h).Nonempty :=
      ⟨⟨θ, t0, h, ∅⟩, ⟨ht0, by simp [h], by simp [h], by simp [h, expFR], by simp⟩,
        by simp [h, disclosed]⟩
    have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
    have hsub : recvInfo p h ⊆ {P : Play Θ | P.θ = θ} := by
      rintro P ⟨hF, hd⟩
      have hx : (expFR Θ, idx θ) ∈ P.hs := mem_of_mem_disclosed (by rw [hd]; exact List.mem_singleton_self _)
      have := hF.2.2.2.1 _ hx
      simp only [expFR, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at this
      exact idx_inj this.symm
    have hbel : recvBelief ν p h = Pi.single θ 1 := by
      ext θ'
      unfold recvBelief
      by_cases hθ : θ' = θ
      · subst hθ; rw [cps_eq_one hν hRs hR hsub]; simp
      · have : ν (recvInfo p h) {P | P.θ = θ'} = 0 := by
          rw [cps_inter hν hRs hR]
          have : {P : Play Θ | P.θ = θ'} ∩ recvInfo p h = ∅ := by
            ext P; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro h1 h2; exact hθ (h1.symm.trans (hsub h2))
          rw [this, hν.empty _ hRs hR]
        rw [this]; simp [Pi.single_apply, hθ]
    obtain ⟨a, ha⟩ := astar_single E hA1 θ
    obtain ⟨h1, h2⟩ := uLow_eq_uBar_of_single E ha
    have hα := hrecv h hR
    rw [hbel] at hα
    have le1 := recvValue_le_uBar E α h _ hα
    have le2 := uLow_le_recvValue E α h _ hα
    unfold Environment.uState
    rw [h2] at le1 ⊢; rw [h1] at le2
    linarith
  unfold senderPayoff Environment.VLow
  refine Finset.sum_congr rfl fun θ _ => ?_
  congr 1
  simp only [recvLaw_stratFR, expect_pure, hval]
  rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

end Infra

end SelectiveDisclosure


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem isClosed_bayesPlausible (E : Environment Θ A) :
    IsClosed {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ} := by
  have : {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ} =
      ⋂ θ, (fun σ : ProbabilityMeasure (Belief Θ) =>
        ∫ π, coordBCF θ π ∂(σ : Measure (Belief Θ))) ⁻¹' {E.π0 θ} := by
    ext σ; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Environment.BayesPlausible]
    rfl
  rw [this]
  exact isClosed_iInter fun θ =>
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _))

theorem isClosed_measure_le {G : Set (Belief Θ)} (hG : IsOpen G) (c : ENNReal) :
    IsClosed {σ : ProbabilityMeasure (Belief Θ) | (σ : Measure (Belief Θ)) G ≤ c} :=
  (lsc_measure_open hG).isClosed_preimage c

/-- Lemma 4, abstract form. -/
theorem lemma4_core [Nonempty A] (E : Environment Θ A) (σstar : ProbabilityMeasure (Belief Θ))
    (hA2 : E.IsUniqueOptimal σstar) (πl : Belief Θ) (hπl : Induces σstar πl) (θ : Θ) (r : ℝ)
    (hr : 0 < r) (hball : ∀ π : Belief Θ, dist π πl < r → (πl : Θ → ℝ) θ / 2 < (π : Θ → ℝ) θ) :
    ∃ η > 0, ∃ ε > 0, ∀ σ : ProbabilityMeasure (Belief Θ), E.BayesPlausible σ →
      E.Vbar - η < E.expUBar σ → ε ≤ E.condOnState σ θ (Metric.ball πl r) := by
  set B := Metric.ball πl r with hB
  set m := ((σstar : Measure (Belief Θ)) B).toReal with hm
  have hm0 : 0 < m := by
    have h1 : (σstar : Measure (Belief Θ)) {πl} ≤ (σstar : Measure (Belief Θ)) B :=
      measure_mono (Set.singleton_subset_iff.2 (Metric.mem_ball_self hr))
    have h2 : (σstar : Measure (Belief Θ)) B ≠ 0 := fun h => hπl (le_antisymm (h ▸ h1) bot_le)
    exact ENNReal.toReal_pos h2 (measure_ne_top _ _)
  set C := {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ ∧
    (σ : Measure (Belief Θ)) B ≤ ENNReal.ofReal (m / 2)} with hC
  have hCc : IsCompact C :=
    ((isClosed_bayesPlausible E).inter (isClosed_measure_le Metric.isOpen_ball _)).isCompact
  -- the key gap: some η > 0 with η ≤ m/2 such that BP σ with large value lies outside C
  obtain ⟨η, hη0, hηm, hηC⟩ : ∃ η > 0, η ≤ m / 2 ∧ ∀ σ ∈ C, E.expUBar σ ≤ E.Vbar - η := by
    by_cases hne : C.Nonempty
    · obtain ⟨σc, hσc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hCc ((usc_expUBar E).upperSemicontinuousOn C)
      have hle : E.expUBar σc ≤ E.Vbar := le_Vbar E σc hσc.1
      have hlt : E.expUBar σc < E.Vbar := by
        refine lt_of_le_of_ne hle fun heq => ?_
        have hopt : E.IsOptimal σc := ⟨hσc.1, heq⟩
        have := hA2.2 σc hopt
        subst this
        have h2 := hσc.2
        have : m ≤ m / 2 := by
          rw [hm]
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h2
            |>.trans (ENNReal.toReal_ofReal (by linarith)).le
        linarith
      refine ⟨min (E.Vbar - E.expUBar σc) (m / 2), lt_min (by linarith) (by linarith),
        min_le_right _ _, fun σ hσ => ?_⟩
      have := hmax hσ
      simp only [Set.mem_setOf_eq] at this
      linarith [min_le_left (E.Vbar - E.expUBar σc) (m / 2)]
    · refine ⟨m / 2, by linarith, le_rfl, fun σ hσ => (hne ⟨σ, hσ⟩).elim⟩
  have hπlθ : 0 < (πl : Θ → ℝ) θ := by
    have := hball πl (by rw [dist_self]; exact hr)
    linarith
  have hπ0 : 0 < E.π0 θ := ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _)
  refine ⟨η, hη0, (πl : Θ → ℝ) θ / (2 * E.π0 θ) * η, by positivity, fun σ hσ hval => ?_⟩
  have hout : σ ∉ C := fun hσC => by linarith [hηC σ hσC]
  have hgt : m / 2 < ((σ : Measure (Belief Θ)) B).toReal := by
    have : ¬ (σ : Measure (Belief Θ)) B ≤ ENNReal.ofReal (m / 2) := fun h => hout ⟨hσ, h⟩
    push_neg at this
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).1 this
  unfold Environment.condOnState
  have hint : IntegrableOn (fun π : Belief Θ => (π : Θ → ℝ) θ / E.π0 θ) B
      (σ : Measure (Belief Θ)) := by
    refine Integrable.integrableOn ?_
    refine Integrable.of_bound ((continuous_coord θ).div_const _).aestronglyMeasurable
      (1 / E.π0 θ) (Eventually.of_forall fun π => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hπ0]
    exact div_le_div_of_nonneg_right (coord_abs_le π θ) hπ0.le
  calc (πl : Θ → ℝ) θ / (2 * E.π0 θ) * η
      ≤ (πl : Θ → ℝ) θ / (2 * E.π0 θ) * ((σ : Measure (Belief Θ)) B).toReal := by
        gcongr; linarith
    _ = ∫ _π in B, (πl : Θ → ℝ) θ / 2 / E.π0 θ ∂(σ : Measure (Belief Θ)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
    _ ≤ ∫ π in B, (π : Θ → ℝ) θ / E.π0 θ ∂(σ : Measure (Belief Θ)) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint
          Metric.isOpen_ball.measurableSet fun π hπ => ?_
        exact div_le_div_of_nonneg_right (hball π hπ).le hπ0.le

end Infra

end SelectiveDisclosure



/-! Existence of an optimal experiment (the value `V̄(π₀)` is attained). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the prior as a point of the simplex -/
noncomputable def priorB (E : Environment Θ A) : Belief Θ := ⟨E.π0, prior_simplex E⟩

/-- the uninformative experiment: all mass on the prior -/
noncomputable def noInfo (E : Environment Θ A) : ProbabilityMeasure (Belief Θ) :=
  ⟨Measure.dirac (priorB E), inferInstance⟩

theorem noInfo_bp (E : Environment Θ A) : E.BayesPlausible (noInfo E) := by
  intro θ
  show ∫ π, (π : Θ → ℝ) θ ∂(Measure.dirac (priorB E)) = E.π0 θ
  rw [integral_dirac]
  rfl

/-- **Existence of an optimal experiment.** For every environment (finite states and actions),
some Bayes-plausible distribution of posteriors attains the commitment value `V̄(π₀)`. -/
theorem exists_optimal [Nonempty A] (E : Environment Θ A) :
    ∃ σ : ProbabilityMeasure (Belief Θ), E.IsOptimal σ := by
  set C := {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ}
  have hCc : IsCompact C := (isClosed_bayesPlausible E).isCompact
  have hne : C.Nonempty := ⟨noInfo E, noInfo_bp E⟩
  obtain ⟨σc, hσc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hCc
    ((usc_expUBar E).upperSemicontinuousOn C)
  refine ⟨σc, hσc, le_antisymm (le_Vbar E σc hσc) (csSup_le ⟨_, σc, hσc, rfl⟩ ?_)⟩
  rintro v ⟨σ, hσ, rfl⟩
  exact hmax hσ

end Infra

end SelectiveDisclosure


/-! Concavity of the commitment value in the prior (splitting). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem uBar_congr {E E' : Environment Θ A} (hus : E'.us = E.us) (hur : E'.ur = E.ur)
    (π : Θ → ℝ) : E'.uBar π = E.uBar π := by
  simp only [Environment.uBar, Environment.Astar, Environment.recvPayoff, hus, hur]

theorem integrable_coord' (σ : ProbabilityMeasure (Belief Θ)) (θ : Θ) :
    Integrable (fun π : Belief Θ => (π : Θ → ℝ) θ) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (continuous_coord θ).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact coord_abs_le π θ)

theorem integrable_uBar' [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ)) :
    Integrable (fun π : Belief Θ => E.uBar (π : Θ → ℝ)) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (measurable_of_Ici fun c => (isClosed_uBar_ge E c).measurableSet).aestronglyMeasurable
    (usBound E) (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le E _)

/-- the mixture `Σ wᵢ σᵢ` of distributions of beliefs -/
noncomputable def mixM {ι : Type*} [Fintype ι] (w : ι → ℝ) (σ : ι → ProbabilityMeasure (Belief Θ)) :
    Measure (Belief Θ) :=
  ∑ i, ENNReal.ofReal (w i) • (σ i : Measure (Belief Θ))

theorem mixM_univ {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (σ : ι → ProbabilityMeasure (Belief Θ)) : mixM w σ Set.univ = 1 := by
  unfold mixM
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]

theorem integral_mixM {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (σ : ι → ProbabilityMeasure (Belief Θ)) (f : Belief Θ → ℝ)
    (hf : ∀ i, Integrable f (σ i : Measure (Belief Θ))) :
    ∫ π, f π ∂(mixM w σ) = ∑ i, w i * ∫ π, f π ∂(σ i : Measure (Belief Θ)) := by
  unfold mixM
  rw [integral_finsetSum_measure fun i _ => (hf i).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 i), smul_eq_mul]

/-- **Concavity of `V̄` in the prior.** If the prior `π₀` of `E` is a convex combination
`Σ wᵢ πᵢ` of the priors of environments `Eᵢ` with the same payoffs, then
`Σ wᵢ V̄(πᵢ) ≤ V̄(π₀)`. -/
theorem Vbar_concave [Nonempty A] {ι : Type*} [Fintype ι] (E : Environment Θ A)
    (Ei : ι → Environment Θ A) (hus : ∀ i, (Ei i).us = E.us) (hur : ∀ i, (Ei i).ur = E.ur)
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hmix : ∀ θ, ∑ i, w i * (Ei i).π0 θ = E.π0 θ) :
    ∑ i, w i * (Ei i).Vbar ≤ E.Vbar := by
  choose σ hσ using fun i => exists_optimal (Ei i)
  have : IsProbabilityMeasure (mixM w σ) := ⟨mixM_univ w hw0 hw1 σ⟩
  set σm : ProbabilityMeasure (Belief Θ) := ⟨mixM w σ, inferInstance⟩
  have hbp : E.BayesPlausible σm := by
    intro θ
    show ∫ π, (π : Θ → ℝ) θ ∂(mixM w σ) = E.π0 θ
    rw [integral_mixM w hw0 σ _ fun i => integrable_coord' (σ i) θ, ← hmix θ]
    exact Finset.sum_congr rfl fun i _ => by rw [(hσ i).1 θ]
  have hval : E.expUBar σm = ∑ i, w i * (Ei i).Vbar := by
    show ∫ π, E.uBar (π : Θ → ℝ) ∂(mixM w σ) = _
    rw [integral_mixM w hw0 σ _ fun i => integrable_uBar' E (σ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hσ i).2]
    unfold Environment.expUBar
    congr 1
    refine integral_congr_ae (ae_of_all _ fun π => ?_)
    exact (uBar_congr (hus i) (hur i) _).symm
  rw [← hval]
  exact le_Vbar E σm hbp

end Infra

end SelectiveDisclosure


/-! The commitment value `cavU` at an arbitrary belief: attainment, `ū ≤ cavU`, and Jensen's
inequality for one experiment (Bayesian updating). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem isClosed_split (μ : Θ → ℝ) :
    IsClosed {σ : ProbabilityMeasure (Belief Θ) | IsSplitOf μ σ} := by
  have : {σ : ProbabilityMeasure (Belief Θ) | IsSplitOf μ σ} =
      ⋂ θ, (fun σ : ProbabilityMeasure (Belief Θ) =>
        ∫ π, coordBCF θ π ∂(σ : Measure (Belief Θ))) ⁻¹' {μ θ} := by
    ext σ; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, IsSplitOf]
    rfl
  rw [this]
  exact isClosed_iInter fun θ =>
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _))

/-- the point mass at a belief -/
noncomputable def diracB (b : Belief Θ) : ProbabilityMeasure (Belief Θ) :=
  ⟨Measure.dirac b, inferInstance⟩

theorem diracB_split (b : Belief Θ) : IsSplitOf (b : Θ → ℝ) (diracB b) := by
  intro θ
  show ∫ π, (π : Θ → ℝ) θ ∂(Measure.dirac b) = _
  rw [integral_dirac]

theorem expUBar_diracB [Nonempty A] (E : Environment Θ A) (b : Belief Θ) :
    E.expUBar (diracB b) = E.uBar (b : Θ → ℝ) := by
  show ∫ π, E.uBar (π : Θ → ℝ) ∂(Measure.dirac b) = _
  rw [integral_dirac]

theorem cavU_bdd [Nonempty A] (E : Environment Θ A) (μ : Θ → ℝ) :
    BddAbove {v | ∃ σ : ProbabilityMeasure (Belief Θ), IsSplitOf μ σ ∧ E.expUBar σ = v} :=
  ⟨usBound E, by rintro v ⟨σ', -, rfl⟩; exact expUBar_le_bound E σ'⟩

theorem le_cavU [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} {σ : ProbabilityMeasure (Belief Θ)}
    (hσ : IsSplitOf μ σ) : E.expUBar σ ≤ E.cavU μ :=
  le_csSup (cavU_bdd E μ) ⟨σ, hσ, rfl⟩

theorem uBar_le_cavU [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    E.uBar μ ≤ E.cavU μ := by
  have := le_cavU E (diracB_split ⟨μ, hμ⟩)
  rwa [expUBar_diracB] at this

/-- the commitment value at a belief is attained -/
theorem cavU_attained [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ σ : ProbabilityMeasure (Belief Θ), IsSplitOf μ σ ∧ E.expUBar σ = E.cavU μ := by
  set C := {σ : ProbabilityMeasure (Belief Θ) | IsSplitOf μ σ}
  have hCc : IsCompact C := (isClosed_split μ).isCompact
  have hne : C.Nonempty := ⟨diracB ⟨μ, hμ⟩, diracB_split ⟨μ, hμ⟩⟩
  obtain ⟨σc, hσc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hCc
    ((usc_expUBar E).upperSemicontinuousOn C)
  refine ⟨σc, hσc, le_antisymm (le_cavU E hσc) (csSup_le ⟨_, σc, hσc, rfl⟩ ?_)⟩
  rintro v ⟨σ, hσ, rfl⟩
  exact hmax hσ

theorem cavU_prior (E : Environment Θ A) : E.cavU E.π0 = E.Vbar := rfl

/-! ### Jensen's inequality for one experiment -/

/-- the probability of outcome `s` under the belief `μ` -/
noncomputable def probOut (μ : Θ → ℝ) (e : Experiment Θ) (s : ℕ) : ℝ :=
  ∑ θ, μ θ * (e θ s).toReal

theorem probOut_nonneg {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (s : ℕ) :
    0 ≤ probOut μ e s :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg

theorem summable_term (μ : Θ → ℝ) (e : Experiment Θ) (θ : Θ) :
    Summable fun s => μ θ * (e θ s).toReal :=
  (pmf_summable_toReal (e θ)).mul_left _

theorem summable_probOut (μ : Θ → ℝ) (e : Experiment Θ) : Summable (probOut μ e) :=
  summable_sum fun θ _ => summable_term μ e θ

theorem tsum_term (μ : Θ → ℝ) (e : Experiment Θ) (θ : Θ) :
    ∑' s, μ θ * (e θ s).toReal = μ θ := by
  rw [(pmf_summable_toReal (e θ)).tsum_mul_left, pmf_tsum_toReal, mul_one]

theorem tsum_probOut {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) :
    ∑' s, probOut μ e s = 1 := by
  unfold probOut
  rw [Summable.tsum_finsetSum fun θ _ => summable_term μ e θ]
  simp_rw [tsum_term]
  exact hμ.2

theorem term_eq_zero {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {e : Experiment Θ} {s : ℕ}
    (h : probOut μ e s = 0) (θ : Θ) : μ θ * (e θ s).toReal = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg)).1 h θ
    (Finset.mem_univ θ)

theorem postOf_simplex {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {e : Experiment Θ} {s : ℕ}
    (h : probOut μ e s ≠ 0) : postOf μ e s ∈ stdSimplex ℝ Θ := by
  have hpos : 0 < probOut μ e s := lt_of_le_of_ne (probOut_nonneg hμ e s) (Ne.symm h)
  refine ⟨fun θ => div_nonneg (mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg) hpos.le, ?_⟩
  unfold postOf
  rw [← Finset.sum_div]
  exact div_self h

theorem probOut_mul_postOf {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (s : ℕ)
    (θ : Θ) : probOut μ e s * postOf μ e s θ = μ θ * (e θ s).toReal := by
  by_cases h : probOut μ e s = 0
  · rw [h, zero_mul, term_eq_zero hμ h θ]
  · unfold postOf; change probOut μ e s * (μ θ * (e θ s).toReal / probOut μ e s) = _
    field_simp

theorem integrable_bdd {ν : Measure (Belief Θ)} [IsFiniteMeasure ν] {f : Belief Θ → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ π, |f π| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun π => by
    rw [Real.norm_eq_abs]; exact hC π)

/-- **Jensen's inequality for an experiment.** Running an experiment `e` at the belief `μ` and then
continuing optimally at every posterior cannot beat the commitment value at `μ`:
`Σ_s P(s) cavU(μ_s) ≤ cavU(μ)`. -/
theorem cavU_jensen [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) :
    ∑' s, probOut μ e s * E.cavU (postOf μ e s) ≤ E.cavU μ := by
  classical
  -- optimal splits of the posteriors
  have hopt : ∀ s, ∃ σ : ProbabilityMeasure (Belief Θ),
      probOut μ e s ≠ 0 → IsSplitOf (postOf μ e s) σ ∧ E.expUBar σ = E.cavU (postOf μ e s) := by
    intro s
    by_cases h : probOut μ e s = 0
    · exact ⟨diracB ⟨μ, hμ⟩, fun h' => absurd h h'⟩
    · obtain ⟨σ, h1, h2⟩ := cavU_attained E (postOf_simplex hμ h)
      exact ⟨σ, fun _ => ⟨h1, h2⟩⟩
  choose σ hσ using hopt
  set P := probOut μ e
  have hP0 : ∀ s, 0 ≤ P s := probOut_nonneg hμ e
  set M : Measure (Belief Θ) := Measure.sum fun s => ENNReal.ofReal (P s) • (σ s : Measure (Belief Θ))
  have hMuniv : M Set.univ = 1 := by
    simp only [M, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hP0 (summable_probOut μ e), tsum_probOut hμ e,
      ENNReal.ofReal_one]
  have hMprob : IsProbabilityMeasure M := ⟨hMuniv⟩
  -- integrals against the mixture
  have hint : ∀ f : Belief Θ → ℝ, Measurable f → ∀ C, (∀ π, |f π| ≤ C) →
      ∫ π, f π ∂M = ∑' s, P s * ∫ π, f π ∂(σ s : Measure (Belief Θ)) := by
    intro f hf C hC
    rw [integral_sum_measure (integrable_bdd hf C hC)]
    refine tsum_congr fun s => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hP0 s), smul_eq_mul]
  set σm : ProbabilityMeasure (Belief Θ) := ⟨M, hMprob⟩
  have hsplit : IsSplitOf μ σm := by
    intro θ
    show ∫ π, (π : Θ → ℝ) θ ∂M = μ θ
    rw [hint _ (continuous_coord θ).measurable 1 fun π => coord_abs_le π θ]
    have : ∀ s, P s * ∫ π, (π : Θ → ℝ) θ ∂(σ s : Measure (Belief Θ)) = μ θ * (e θ s).toReal := by
      intro s
      by_cases h : P s = 0
      · rw [h, zero_mul, term_eq_zero hμ h θ]
      · rw [(hσ s h).1 θ]; exact probOut_mul_postOf hμ e s θ
    simp_rw [this]
    exact tsum_term μ e θ
  have hval : E.expUBar σm = ∑' s, P s * E.cavU (postOf μ e s) := by
    show ∫ π, E.uBar (π : Θ → ℝ) ∂M = _
    rw [hint _ (measurable_of_Ici fun c => (isClosed_uBar_ge E c).measurableSet) (usBound E)
      fun π => abs_uBar_le E _]
    refine tsum_congr fun s => ?_
    by_cases h : P s = 0
    · rw [h, zero_mul, zero_mul]
    · rw [← (hσ s h).2]; rfl
  rw [← hval]
  exact le_cavU E hsplit

end Infra

end SelectiveDisclosure


/-! Jensen's inequality for one experiment, for any bounded concave function on the simplex
(countably many outcomes, via finite truncation and a remainder posterior). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- the remainder belief after removing the outcomes `s < n` -/
noncomputable def remB (μ : Θ → ℝ) (e : Experiment Θ) (n : ℕ) (θ : Θ) : ℝ :=
  if ∑ s ∈ Finset.range n, probOut μ e s < 1 then
    (μ θ - ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal) / (1 - ∑ s ∈ Finset.range n, probOut μ e s)
  else μ θ

theorem partial_term_le {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) (θ : Θ) :
    ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal ≤ μ θ := by
  calc ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal ≤ ∑' s, μ θ * (e θ s).toReal :=
        (summable_term μ e θ).sum_le_tsum _ fun s _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg
    _ = μ θ := tsum_term μ e θ

theorem sum_partial_terms (μ : Θ → ℝ) (e : Experiment Θ) (n : ℕ) :
    ∑ θ, ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal = ∑ s ∈ Finset.range n, probOut μ e s := by
  unfold probOut; rw [Finset.sum_comm]

theorem remB_simplex {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) :
    remB μ e n ∈ stdSimplex ℝ Θ := by
  unfold remB
  split_ifs with h
  · have hpos : 0 < 1 - ∑ s ∈ Finset.range n, probOut μ e s := by linarith
    refine ⟨fun θ => div_nonneg (by linarith [partial_term_le hμ e n θ]) hpos.le, ?_⟩
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_partial_terms, hμ.2]
    exact div_self hpos.ne'
  · exact hμ

theorem sum_probOut_le {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) :
    ∑ s ∈ Finset.range n, probOut μ e s ≤ 1 := by
  rw [← tsum_probOut hμ e]
  exact (summable_probOut μ e).sum_le_tsum _ fun s _ => probOut_nonneg hμ e s

/-- the finite Jensen step with the remainder belief -/
theorem jensen_trunc {G : (Θ → ℝ) → ℝ} (hG : ConcaveOn ℝ (stdSimplex ℝ Θ) G)
    {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) :
    ∑ s ∈ Finset.range n, probOut μ e s * G (postOf μ e s) +
      (1 - ∑ s ∈ Finset.range n, probOut μ e s) * G (remB μ e n) ≤ G μ := by
  classical
  set m := ∑ s ∈ Finset.range n, probOut μ e s with hm
  have hm1 : m ≤ 1 := sum_probOut_le hμ e n
  -- weights on `Option ℕ`: `some s` for `s < n`, `none` for the remainder
  let w : Option ℕ → ℝ := fun o => match o with
    | some s => probOut μ e s
    | none => 1 - m
  let z : Option ℕ → Θ → ℝ := fun o => match o with
    | some s => if probOut μ e s = 0 then μ else postOf μ e s
    | none => remB μ e n
  let T : Finset (Option ℕ) := Finset.insertNone (Finset.range n)
  have hw0 : ∀ o ∈ T, 0 ≤ w o := by
    intro o _
    cases o with
    | none => show 0 ≤ 1 - m; linarith
    | some s => exact probOut_nonneg hμ e s
  have hw1 : ∑ o ∈ T, w o = 1 := by
    simp only [T, Finset.sum_insertNone, w]; rw [← hm]; ring
  have hz : ∀ o ∈ T, z o ∈ stdSimplex ℝ Θ := by
    intro o _
    cases o with
    | none => exact remB_simplex hμ e n
    | some s =>
      show (if probOut μ e s = 0 then μ else postOf μ e s) ∈ stdSimplex ℝ Θ
      split_ifs with h
      · exact hμ
      · exact postOf_simplex hμ h
  have hJ := hG.le_map_sum hw0 hw1 hz
  have hbar : ∑ o ∈ T, w o • z o = μ := by
    funext θ
    simp only [T, Finset.sum_insertNone, w, z, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hs : ∀ s ∈ Finset.range n, probOut μ e s *
        (if probOut μ e s = 0 then μ else postOf μ e s) θ = μ θ * (e θ s).toReal := by
      intro s _
      split_ifs with h
      · rw [h, zero_mul, term_eq_zero hμ h θ]
      · exact probOut_mul_postOf hμ e s θ
    rw [Finset.sum_congr rfl hs]
    unfold remB
    split_ifs with h
    · rw [← hm]
      have hpos : (1 - m) ≠ 0 := by rw [hm]; linarith
      field_simp
      ring
    · have hm' : m = 1 := le_antisymm hm1 (not_lt.1 h)
      rw [hm', sub_self, zero_mul, zero_add]
      -- all mass is in the first `n` outcomes
      have hrest : ∑ θ', (μ θ' - ∑ s ∈ Finset.range n, μ θ' * (e θ' s).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, sum_partial_terms, hμ.2, ← hm, hm', sub_self]
      have hnn : ∀ θ' ∈ Finset.univ, 0 ≤ μ θ' - ∑ s ∈ Finset.range n, μ θ' * (e θ' s).toReal :=
        fun θ' _ => by linarith [partial_term_le hμ e n θ']
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hrest θ (Finset.mem_univ θ)
      linarith
  rw [hbar] at hJ
  refine le_trans (le_of_eq ?_) hJ
  simp only [T, Finset.sum_insertNone, w, z, smul_eq_mul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [h, zero_mul, zero_mul]
  · rfl

/-- **Jensen's inequality for an experiment and a bounded concave function.** -/
theorem concave_jensen {G : (Θ → ℝ) → ℝ} (hG : ConcaveOn ℝ (stdSimplex ℝ Θ) G) (C : ℝ)
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |G μ| ≤ C) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) :
    ∑' s, probOut μ e s * G (postOf μ e s) ≤ G μ := by
  have hbd : ∀ s, |probOut μ e s * G (postOf μ e s)| ≤ C * probOut μ e s := by
    intro s
    rw [abs_mul, abs_of_nonneg (probOut_nonneg hμ e s), mul_comm]
    by_cases h : probOut μ e s = 0
    · rw [h]; simp
    · exact mul_le_mul_of_nonneg_right (hC _ (postOf_simplex hμ h)) (probOut_nonneg hμ e s)
  have hsum : Summable fun s => probOut μ e s * G (postOf μ e s) :=
    Summable.of_norm_bounded ((summable_probOut μ e).mul_left C) (fun s => by
      rw [Real.norm_eq_abs]; exact hbd s)
  have hlim : Tendsto (fun n => ∑ s ∈ Finset.range n, probOut μ e s * G (postOf μ e s))
      atTop (𝓝 (∑' s, probOut μ e s * G (postOf μ e s))) := hsum.hasSum.tendsto_sum_nat
  have hm : Tendsto (fun n => ∑ s ∈ Finset.range n, probOut μ e s) atTop (𝓝 1) := by
    rw [← tsum_probOut hμ e]; exact (summable_probOut μ e).hasSum.tendsto_sum_nat
  have hub : ∀ n, ∑ s ∈ Finset.range n, probOut μ e s * G (postOf μ e s) ≤
      G μ + C * (1 - ∑ s ∈ Finset.range n, probOut μ e s) := by
    intro n
    have h1 := jensen_trunc hG hμ e n
    have h2 : -C ≤ G (remB μ e n) := (abs_le.1 (hC _ (remB_simplex hμ e n))).1
    have h3 : 0 ≤ 1 - ∑ s ∈ Finset.range n, probOut μ e s := by linarith [sum_probOut_le hμ e n]
    nlinarith
  have hlim2 : Tendsto (fun n => G μ + C * (1 - ∑ s ∈ Finset.range n, probOut μ e s)) atTop
      (𝓝 (G μ + C * (1 - 1))) := tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub hm))
  have := le_of_tendsto_of_tendsto hlim hlim2 (Eventually.of_forall hub)
  simpa using this

end Infra

end SelectiveDisclosure


/-! The recommendation linear program: obedient joint distributions of states and
recommendations (an action, or `none` = "conceal", worth an outside value `v`). Its value
`lpVal v b = max { Σ J(θ,a) uˢ(a) + v Σ J(θ,none) }` over obedient joints with state marginal `b`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace LP

open Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)

/-- obedience of the recommended actions -/
def Obedient (J : Θ → Option A → ℝ) : Prop :=
  ∀ a a' : A, 0 ≤ ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a')

/-- obedient joints with state marginal `b` -/
def jointSet (b : Θ → ℝ) : Set (Θ → Option A → ℝ) :=
  {J | (∀ θ o, 0 ≤ J θ o) ∧ (∀ θ, ∑ o, J θ o = b θ) ∧ Obedient E J}

/-- the value of a recommendation -/
def val (v : ℝ) : Option A → ℝ
  | some a => E.us a
  | none => v

/-- the objective -/
noncomputable def lpObj (v : ℝ) (J : Θ → Option A → ℝ) : ℝ := ∑ θ, ∑ o, J θ o * val E v o

/-- the value of the program -/
noncomputable def lpVal (v : ℝ) (b : Θ → ℝ) : ℝ := sSup (lpObj E v '' jointSet E b)

theorem continuous_lpObj (v : ℝ) : Continuous (lpObj E v) := by
  unfold lpObj; fun_prop

theorem lpObj_add (v : ℝ) (J J' : Θ → Option A → ℝ) :
    lpObj E v (J + J') = lpObj E v J + lpObj E v J' := by
  unfold lpObj; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem lpObj_smul (v c : ℝ) (J : Θ → Option A → ℝ) : lpObj E v (c • J) = c * lpObj E v J := by
  unfold lpObj; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; congr 1
  ext; ring

theorem isClosed_jointSet (b : Θ → ℝ) : IsClosed (jointSet E b) := by
  have h1 : IsClosed {J : Θ → Option A → ℝ | ∀ θ o, 0 ≤ J θ o} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_iInter fun o =>
      isClosed_le continuous_const ((continuous_apply o).comp (continuous_apply θ))
  have h2 : IsClosed {J : Θ → Option A → ℝ | ∀ θ, ∑ o, J θ o = b θ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {J : Θ → Option A → ℝ | Obedient E J} := by
    simp only [Obedient, Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
      (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem jointSet_bound {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) (θ : Θ)
    (o : Option A) : J θ o ≤ b θ := by
  rw [← hJ.2.1 θ]
  exact Finset.single_le_sum (fun o _ => hJ.1 θ o) (Finset.mem_univ o)

theorem isCompact_jointSet (b : Θ → ℝ) : IsCompact (jointSet E b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_jointSet E b) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ θ, |b θ|, fun J hJ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun θ => ?_
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun o => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hJ.1 θ o)]
  exact (jointSet_bound E hJ θ o).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun θ => |b θ|) (fun θ _ => abs_nonneg _) (Finset.mem_univ θ)))

/-- the all-conceal joint -/
def concealJ (b : Θ → ℝ) : Θ → Option A → ℝ := fun θ o => if o = none then b θ else 0

theorem concealJ_mem {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) : concealJ b ∈ jointSet E b := by
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · unfold concealJ; split_ifs; exact hb θ; exact le_refl _
  · simp [concealJ]
  · simp [concealJ]

theorem convex_jointSet (b : Θ → ℝ) : Convex ℝ (jointSet E b) := by
  intro J hJ J' hJ' c d hc hd hcd
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc (hJ.1 θ o)) (mul_nonneg hd (hJ'.1 θ o))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hJ.2.1 θ, hJ'.2.1 θ]
    rw [← add_mul, hcd, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 := hJ.2.2 a a'
    have h2 := hJ'.2.2 a a'
    have e1 : ∑ θ, c * J θ (some a) * (E.ur θ a - E.ur θ a') =
        c * ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    have e2 : ∑ θ, d * J' θ (some a) * (E.ur θ a - E.ur θ a') =
        d * ∑ θ, J' θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    rw [e1, e2]
    exact add_nonneg (mul_nonneg hc h1) (mul_nonneg hd h2)

theorem bddAbove_lpObj (v : ℝ) (b : Θ → ℝ) : BddAbove (lpObj E v '' jointSet E b) :=
  ((isCompact_jointSet E b).image (continuous_lpObj E v)).isBounded.bddAbove

theorem le_lpVal {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) :
    lpObj E v J ≤ lpVal E v b :=
  le_csSup (bddAbove_lpObj E v b) ⟨J, hJ, rfl⟩

/-- an optimal joint exists -/
theorem exists_opt (v : ℝ) {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    ∃ J ∈ jointSet E b, lpObj E v J = lpVal E v b := by
  obtain ⟨J, hJ, hmax⟩ := (isCompact_jointSet E b).exists_isMaxOn ⟨_, concealJ_mem E hb⟩
    (continuous_lpObj E v).continuousOn
  refine ⟨J, hJ, le_antisymm (le_lpVal E hJ) (csSup_le ⟨_, _, concealJ_mem E hb, rfl⟩ ?_)⟩
  rintro _ ⟨J', hJ', rfl⟩
  exact hmax hJ'

theorem lpVal_concave (v : ℝ) : ConcaveOn ℝ (stdSimplex ℝ Θ) (lpVal E v) := by
  refine ⟨convex_stdSimplex ℝ Θ, fun b1 hb1 b2 hb2 c d hc hd hcd => ?_⟩
  obtain ⟨J1, hJ1, h1⟩ := exists_opt E v hb1.1
  obtain ⟨J2, hJ2, h2⟩ := exists_opt E v hb2.1
  have hmem : c • J1 + d • J2 ∈ jointSet E (c • b1 + d • b2) := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hc (hJ1.1 θ o)) (mul_nonneg hd (hJ2.1 θ o))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hJ1.2.1 θ, hJ2.2.1 θ]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      have e1 : ∑ θ, c * J1 θ (some a) * (E.ur θ a - E.ur θ a') =
          c * ∑ θ, J1 θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; congr 1; ext; ring
      have e2 : ∑ θ, d * J2 θ (some a) * (E.ur θ a - E.ur θ a') =
          d * ∑ θ, J2 θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; congr 1; ext; ring
      rw [e1, e2]
      exact add_nonneg (mul_nonneg hc (hJ1.2.2 a a')) (mul_nonneg hd (hJ2.2.2 a a'))
  have := le_lpVal (v := v) E hmem
  rw [lpObj_add, lpObj_smul, lpObj_smul, h1, h2] at this
  simpa [smul_eq_mul] using this

/-- recommending a fixed best reply -/
theorem uBar_le_lpVal [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    E.uBar q ≤ lpVal E v q := by
  obtain ⟨a, ha, hu⟩ := uBar_mem E q
  let J : Θ → Option A → ℝ := fun θ o => if o = some a then q θ else 0
  have hJ : J ∈ jointSet E q := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a1 a' => ?_⟩
    · simp only [J]; split_ifs; exact hq.1 θ; exact le_refl _
    · simp [J]
    · simp only [J, Option.some.injEq]
      by_cases h : a1 = a
      · subst h
        simp only [if_true]
        have := ha a'
        unfold Environment.recvPayoff at this
        rw [← sub_nonneg, ← Finset.sum_sub_distrib] at this
        simpa [mul_sub] using this
      · simp [h]
  have hobj : lpObj E v J = E.us a := by
    unfold lpObj
    simp only [J]
    have : ∀ θ, ∑ o, (if o = some a then q θ else 0) * val E v o = q θ * E.us a := by
      intro θ
      rw [Finset.sum_eq_single (some a)]
      · simp [val]
      · intro o _ ho; simp [ho]
      · simp
    simp only [this, ← Finset.sum_mul, hq.2, one_mul]
  rw [← hu, ← hobj]
  exact le_lpVal E hJ

theorem v_le_lpVal (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) : v ≤ lpVal E v q := by
  have hobj : lpObj E v (concealJ q) = v := by
    unfold lpObj concealJ
    have : ∀ θ, ∑ o : Option A, (if o = none then q θ else 0) * val E v o = q θ * v := by
      intro θ
      rw [Finset.sum_eq_single none]
      · simp [val]
      · intro o _ ho; simp [ho]
      · simp
    simp only [this, ← Finset.sum_mul, hq.2, one_mul]
  calc v = lpObj E v (concealJ q) := hobj.symm
    _ ≤ lpVal E v q := le_lpVal E (concealJ_mem E hq.1)

/-- a sender-preferred best reply at the point mass -/
theorem exists_state_act [Nonempty A] (θ : Θ) :
    ∃ a ∈ E.Astar (Pi.single θ 1), E.us a = E.uState θ := uBar_mem E _

theorem recvPayoff_single (θ : Θ) (a : A) : E.recvPayoff (Pi.single θ 1) a = E.ur θ a := by
  unfold Environment.recvPayoff
  rw [Finset.sum_eq_single θ]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

/-- revealing the state and disclosing iff it beats `v` -/
theorem sum_max_le_lpVal [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    ∑ θ, q θ * max (E.uState θ) v ≤ lpVal E v q := by
  classical
  choose ac hac hus using exists_state_act E
  let J : Θ → Option A → ℝ := fun θ o =>
    if v ≤ E.uState θ then (if o = some (ac θ) then q θ else 0) else (if o = none then q θ else 0)
  have hJ : J ∈ jointSet E q := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [J]; split_ifs <;> first | exact hq.1 θ | exact le_refl _
    · simp only [J]; split_ifs <;> simp
    · refine Finset.sum_nonneg fun θ _ => ?_
      by_cases h1 : v ≤ E.uState θ
      · by_cases h2 : a = ac θ
        · have hJa : J θ (some a) = q θ := by simp [J, h1, h2]
          have := hac θ a'
          rw [recvPayoff_single, recvPayoff_single] at this
          rw [hJa, h2]
          exact mul_nonneg (hq.1 θ) (by linarith)
        · have hJa : J θ (some a) = 0 := by simp [J, h1, h2]
          rw [hJa, zero_mul]
      · have hJa : J θ (some a) = 0 := by simp [J, h1]
        rw [hJa, zero_mul]
  have hobj : lpObj E v J = ∑ θ, q θ * max (E.uState θ) v := by
    unfold lpObj
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [J]
    split_ifs with h1
    · rw [Finset.sum_eq_single (some (ac θ))]
      · simp [val, hus θ, max_eq_left h1]
      · intro o _ ho; simp [ho]
      · simp
    · rw [Finset.sum_eq_single none]
      · simp [val, max_eq_right (le_of_lt (not_le.1 h1))]
      · intro o _ ho; simp [ho]
      · simp
  rw [← hobj]
  exact le_lpVal E hJ

/-- at a point mass the program is worth `max(u(θ), v)` -/
theorem lpVal_single_le [Nonempty A] (v : ℝ) (θ : Θ) :
    lpVal E v (Pi.single θ 1) ≤ max (E.uState θ) v := by
  refine csSup_le ⟨_, _, concealJ_mem E (fun θ' => by
    by_cases h : θ' = θ <;> simp [Pi.single_apply, h]), rfl⟩ ?_
  rintro _ ⟨J, hJ, rfl⟩
  have hrow : ∀ θ', θ' ≠ θ → ∀ o, J θ' o = 0 := by
    intro θ' h o
    have := jointSet_bound E hJ θ' o
    simp only [Pi.single_apply, h, if_false] at this
    exact le_antisymm this (hJ.1 θ' o)
  unfold lpObj
  rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [hrow θ' h]) (by simp)]
  have hsum : ∑ o, J θ o = 1 := by rw [hJ.2.1 θ]; simp
  calc ∑ o, J θ o * val E v o ≤ ∑ o, J θ o * max (E.uState θ) v := by
        refine Finset.sum_le_sum fun o _ => ?_
        cases o with
        | none => exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hJ.1 θ none)
        | some a =>
          by_cases hz : J θ (some a) = 0
          · rw [hz, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (hJ.1 θ (some a))
            have hpos : 0 < J θ (some a) := lt_of_le_of_ne (hJ.1 θ (some a)) (Ne.symm hz)
            have hA : a ∈ E.Astar (Pi.single θ 1) := by
              intro a'
              have hob := hJ.2.2 a a'
              rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [hrow θ' h]) (by simp)] at hob
              rw [recvPayoff_single, recvPayoff_single]
              have := (mul_nonneg_iff_of_pos_left hpos).1 hob
              linarith
            exact (us_le_uBar E hA).trans (le_max_left _ _)
    _ = max (E.uState θ) v := by rw [← Finset.sum_mul, hsum, one_mul]

theorem lpVal_le_bound [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    lpVal E v q ≤ usBound E + |v| := by
  refine csSup_le ⟨_, _, concealJ_mem E hq.1, rfl⟩ ?_
  rintro _ ⟨J, hJ, rfl⟩
  have hval : ∀ o, val E v o ≤ usBound E + |v| := by
    intro o
    cases o with
    | none => show v ≤ _; linarith [le_abs_self v, abs_nonneg (E.us (Classical.arbitrary A)),
        show 0 ≤ usBound E from Finset.sum_nonneg fun a _ => abs_nonneg _]
    | some a => show E.us a ≤ _; linarith [le_abs_self (E.us a), abs_us_le E a, abs_nonneg v]
  unfold lpObj
  calc ∑ θ, ∑ o, J θ o * val E v o ≤ ∑ θ, ∑ o, J θ o * (usBound E + |v|) :=
        Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left (hval o) (hJ.1 θ o)
    _ = usBound E + |v| := by
        simp only [← Finset.sum_mul, hJ.2.1, hq.2, one_mul]

theorem abs_lpVal_le [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    |lpVal E v q| ≤ usBound E + |v| := by
  rw [abs_le]
  refine ⟨?_, lpVal_le_bound E v hq⟩
  have h1 := v_le_lpVal E v hq
  have h2 : 0 ≤ usBound E := Finset.sum_nonneg fun a _ => abs_nonneg _
  linarith [neg_abs_le v]

/-- **Jensen's inequality for the program value.** -/
theorem lpVal_jensen [Nonempty A] (v : ℝ) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) :
    ∑' s, probOut μ e s * lpVal E v (postOf μ e s) ≤ lpVal E v μ :=
  concave_jensen (lpVal_concave E v) _ (fun μ hμ => abs_lpVal_le E v hμ) hμ e

/-- the mass of a recommendation -/
def mass (J : Θ → Option A → ℝ) (o : Option A) : ℝ := ∑ θ, J θ o

/-- after an optimal recommendation the program is worth no more than the recommendation -/
theorem lpVal_post_le (v : ℝ) {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b)
    (hopt : lpObj E v J = lpVal E v b) {o : Option A} (ho : 0 < mass J o) :
    lpVal E v (fun θ => J θ o / mass J o) ≤ val E v o := by
  set P := mass J o with hP
  by_contra hcon
  push_neg at hcon
  have hne : (lpObj E v '' jointSet E (fun θ => J θ o / P)).Nonempty :=
    ⟨_, _, concealJ_mem E (fun θ => div_nonneg (hJ.1 θ o) ho.le), rfl⟩
  obtain ⟨_, ⟨J', hJ', rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hcon
  let J'' : Θ → Option A → ℝ := fun θ o' => J θ o' - (if o' = o then J θ o else 0) + P * J' θ o'
  have hmem : J'' ∈ jointSet E b := by
    refine ⟨fun θ o' => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [J'']
      have := mul_nonneg ho.le (hJ'.1 θ o')
      split_ifs with h
      · subst h; linarith
      · linarith [hJ.1 θ o']
    · simp only [J'', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hJ'.2.1 θ,
        hJ.2.1 θ, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      field_simp
      ring
    · have h1 := hJ.2.2 a a'
      have h2 := hJ'.2.2 a a'
      simp only [J'', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have e2 : ∑ θ, P * J' θ (some a) * (E.ur θ a - E.ur θ a') =
          P * ∑ θ, J' θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; congr 1; ext; ring
      rw [e2]
      by_cases hao : some a = o
      · have hz : ∀ θ, (J θ (some a) - (if some a = o then J θ o else 0)) = 0 := by
          intro θ; rw [if_pos hao, hao, sub_self]
        have : ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') -
            ∑ θ, (if some a = o then J θ o else 0) * (E.ur θ a - E.ur θ a') = 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun θ _ => ?_
          rw [← sub_mul, hz θ, zero_mul]
        rw [this, zero_add]
        exact mul_nonneg ho.le h2
      · simp only [hao, if_false, zero_mul, Finset.sum_const_zero, sub_zero]
        exact add_nonneg h1 (mul_nonneg ho.le h2)
  have hobj : lpObj E v J'' = lpObj E v J - P * val E v o + P * lpObj E v J' := by
    unfold lpObj
    simp only [J'', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ θ, ∑ o', (if o' = o then J θ o else 0) * val E v o' = P * val E v o := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hP, mass, Finset.sum_mul]
    have e2 : ∑ θ, ∑ o', P * J' θ o' * val E v o' = P * ∑ θ, ∑ o', J' θ o' * val E v o' := by
      rw [Finset.mul_sum]; congr 1; ext θ; rw [Finset.mul_sum]; congr 1; ext; ring
    rw [e1, e2]
  have := le_lpVal (v := v) E hmem
  rw [hobj, hopt] at this
  nlinarith

end LP

end SelectiveDisclosure


/-! The sender strategy of the existence construction. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

/-- the history starts with an off-path initial experiment -/
def OffHead (h : Hist Θ) : Prop := ∃ x' r, h = x' :: r ∧ x'.1 ≠ σE

open Classical in
/-- experimenting: after an off-path initial experiment, run the revealing experiment until the
state is revealed; otherwise stop -/
noncomputable def nextU (h : Hist Θ) : PMF (Option (Experiment Θ)) :=
  if OffHead σE h ∧ ¬ Revealed h then PMF.pure (some revE) else PMF.pure none

/-- `hs` is the designated history of the off-path set `x' :: g` -/
def Desig (hs : Hist Θ) (x' : Experiment Θ × ℕ) (g : Hist Θ) : Prop :=
  hs = x' :: (g ++ [(zexp E v0 (x' :: g), 1)]) ∧ g ≠ [] ∧ x'.1 ≠ σE ∧ ¬ Revealed (x' :: g) ∧
    ¬ Case2 E (v0 x') (St (x' :: g))

open Classical in
/-- the state with a given code -/
noncomputable def decode (E : Environment Θ A) (s : ℕ) : Θ :=
  if h : ∃ θ, code θ = s then Classical.choose h else E.prior.support_nonempty.choose

/-- the main-path disclosure after the revealing experiment: conceal with probability `c` -/
noncomputable def mixD (c : ℝ) : PMF (Finset ℕ) :=
  (bern c).map fun o => if o = 1 then (∅ : Finset ℕ) else {1}

open Classical in
/-- disclose the payoff-maximizing set (by designed values), the empty set first in ties -/
noncomputable def argD (hs : Hist Θ) : Finset ℕ :=
  if ∀ D ∈ (Finset.Icc 1 (hs.length - 1)).powerset, Rt E v0 (disclosed hs D) ≤ vOf v0 hs then ∅
  else Classical.choose ((Finset.Icc 1 (hs.length - 1)).powerset.exists_max_image
    (fun D => Rt E v0 (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)

theorem argD_mem (hs : Hist Θ) : argD E v0 hs ⊆ Finset.Icc 1 (hs.length - 1) := by
  unfold argD
  split_ifs with h
  · exact Finset.empty_subset _
  · exact Finset.mem_powerset.1 (Classical.choose_spec ((Finset.Icc 1 (hs.length - 1)).powerset.exists_max_image
      (fun D => Rt E v0 (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)).1

open Classical in
/-- disclosure -/
noncomputable def discU (hs : Hist Θ) : PMF (Finset ℕ) :=
  if hd : ∃ x' g, Desig E v0 σE hs x' g then
    PMF.pure (Finset.Icc 1 (Classical.choose (Classical.choose_spec hd)).length)
  else if hm : ∃ x' s, hs = [x', (revE, s)] ∧ x'.1 ≠ σE then
    mixD (cc (Classical.choose hm) (decode E (Classical.choose (Classical.choose_spec hm))))
  else if OffHead σE hs ∧ Revealed hs then
    (if vOf v0 hs < E.uState (thStar E hs) then PMF.pure (Finset.Icc 1 (hs.length - 1))
      else PMF.pure ∅)
  else if OffHead σE hs then PMF.pure (argD E v0 hs)
  else PMF.pure ∅

/-- the sender strategy -/
noncomputable def sigU : SenderStrategy Θ where
  init := PMF.pure σE
  next _ h := nextU σE h
  disclose _ hs := discU E v0 σE cc hs

theorem mixD_support {c : ℝ} {D : Finset ℕ} (h : mixD c D ≠ 0) : D = ∅ ∨ D = {1} := by
  unfold mixD at h
  rw [← PMF.mem_support_iff, PMF.support_map] at h
  obtain ⟨o, -, rfl⟩ := h
  by_cases ho : o = 1
  · left; simp [ho]
  · right; simp [ho]

theorem pure_ne {X : Type*} {a b : X} (h : (PMF.pure a) b ≠ 0) : b = a := by
  by_contra hc; exact h (by simp [PMF.pure_apply, hc])

theorem sigU_wf : WellFormed (sigU E v0 σE cc) := by
  intro t hs D hD
  simp only [sigU, discU] at hD
  split_ifs at hD with hd hm hr ho h5
  · obtain rfl := pure_ne hD
    obtain ⟨hx, -⟩ := Classical.choose_spec (Classical.choose_spec hd)
    intro i hi
    rw [hx]
    simp only [Finset.mem_Icc, List.length_cons, List.length_append, List.length_singleton] at hi ⊢
    omega
  · obtain ⟨hx, -⟩ := Classical.choose_spec (Classical.choose_spec hm)
    rcases mixD_support hD with rfl | rfl
    · exact Finset.empty_subset _
    · rw [hx]; intro i hi; simp at hi ⊢; omega
  · obtain rfl := pure_ne hD; exact subset_rfl
  · obtain rfl := pure_ne hD; exact Finset.empty_subset _
  · obtain rfl := pure_ne hD; exact argD_mem E v0 hs
  · obtain rfl := pure_ne hD; exact Finset.empty_subset _

end Unb

end SelectiveDisclosure


/-! The receiver strategy of the existence construction and its values. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A)

theorem uBar_attained (π : Θ → ℝ) : ∃ a ∈ E.Astar π, E.us a = E.uBar π :=
  ((Set.toFinite _).image _).isClosed.csSup_mem ((Bridge.astar_ne E π).image E.us)
    ((Set.toFinite _).image _).bddAbove

theorem uLow_attained (π : Θ → ℝ) : ∃ a ∈ E.Astar π, E.us a = E.uLow π :=
  ((Set.toFinite _).image _).isClosed.csInf_mem ((Bridge.astar_ne E π).image E.us)
    ((Set.toFinite _).image _).bddBelow

/-- a sender-preferred best reply -/
noncomputable def bestU (π : Θ → ℝ) : A := Classical.choose (uBar_attained E π)

/-- a sender-worst best reply -/
noncomputable def worstU (π : Θ → ℝ) : A := Classical.choose (uLow_attained E π)

theorem bestU_mem (π : Θ → ℝ) : bestU E π ∈ E.Astar π := (Classical.choose_spec (uBar_attained E π)).1
theorem us_bestU (π : Θ → ℝ) : E.us (bestU E π) = E.uBar π :=
  (Classical.choose_spec (uBar_attained E π)).2
theorem worstU_mem (π : Θ → ℝ) : worstU E π ∈ E.Astar π :=
  (Classical.choose_spec (uLow_attained E π)).1
theorem us_worstU (π : Θ → ℝ) : E.us (worstU E π) = E.uLow π :=
  (Classical.choose_spec (uLow_attained E π)).2

/-- mix `b` with probability `r` and `a` otherwise -/
noncomputable def mix2 (a b : A) (r : ℝ) : PMF A := (bern r).map fun o => if o = 1 then b else a

open Classical in
/-- the best reply mixing to give the sender exactly `v` when possible, else the worst reply -/
noncomputable def tgt (v : ℝ) (π : Θ → ℝ) : PMF A :=
  if E.uLow π ≤ v ∧ v ≤ E.uBar π ∧ E.uLow π < E.uBar π then
    mix2 (worstU E π) (bestU E π) ((v - E.uLow π) / (E.uBar π - E.uLow π))
  else PMF.pure (worstU E π)

variable (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)

open Classical in
/-- the receiver strategy, given receiver beliefs `μ` -/
noncomputable def alphaU (μ : Hist Θ → Θ → ℝ) : ReceiverStrategy Θ A := fun h =>
  match h with
  | [] => PMF.pure (worstU E (μ h))
  | x :: r =>
    if x.1 = σE then (if r = [] then PMF.pure (bestU E (μ h)) else PMF.pure (worstU E (μ h)))
    else if r = [] then lx x else tgt E (v0 x) (μ h)

theorem mix2_support {a b : A} {r : ℝ} {c : A} (h : mix2 a b r c ≠ 0) : c = a ∨ c = b := by
  unfold mix2 at h
  rw [← PMF.mem_support_iff, PMF.support_map] at h
  obtain ⟨o, -, rfl⟩ := h
  by_cases ho : o = 1
  · right; simp [ho]
  · left; simp [ho]

theorem tgt_support {v : ℝ} {π : Θ → ℝ} {a : A} (h : tgt E v π a ≠ 0) : a ∈ E.Astar π := by
  unfold tgt at h
  split_ifs at h
  · rcases mix2_support h with rfl | rfl
    · exact worstU_mem E π
    · exact bestU_mem E π
  · rw [pure_ne h]; exact worstU_mem E π

/-- the receiver best-responds at every information set other than the off-path singletons -/
theorem alphaU_opt (μ : Hist Θ → Θ → ℝ) (h : Hist Θ)
    (hx : ∀ x, h = [x] → x.1 ≠ σE → ∀ a, lx x a ≠ 0 → a ∈ E.Astar (μ h)) (a : A)
    (ha : alphaU E v0 σE lx μ h a ≠ 0) : a ∈ E.Astar (μ h) := by
  cases h with
  | nil => simp only [alphaU] at ha; rw [pure_ne ha]; exact worstU_mem E _
  | cons x r =>
    simp only [alphaU] at ha
    split_ifs at ha with h1 h2 h3
    · rw [pure_ne ha]; exact bestU_mem E _
    · rw [pure_ne ha]; exact worstU_mem E _
    · subst h3; exact hx x rfl h1 a ha
    · exact tgt_support E ha

/-! ### Values -/

theorem recvValue_pure (α : ReceiverStrategy Θ A) (h : Hist Θ) (a : A) (hα : α h = PMF.pure a) :
    recvValue E α h = E.us a := by
  unfold recvValue
  rw [hα]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp

theorem expect_mix2 (a b : A) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∑ c, (mix2 a b r c).toReal * E.us c = r * E.us b + (1 - r) * E.us a := by
  classical
  unfold mix2
  have hmap : ∀ c, ((bern r).map fun o => if o = 1 then b else a) c =
      ∑' o, if c = (if o = 1 then b else a) then bern r o else 0 := fun c => PMF.map_apply _ _ _
  have hsupp : ∀ o, o ≠ 1 → o ≠ 2 → bern r o = 0 := fun o h1 h2 => bern_other h1 h2
  by_cases hab : a = b
  · subst hab
    have : ((bern r).map fun o => if o = 1 then a else a) = PMF.pure a := by
      simp only [ite_self]; exact PMF.map_const _ _
    rw [this, Finset.sum_eq_single a]
    · simp; ring
    · intro c _ hc; simp [PMF.pure_apply, hc]
    · simp
  · have hb : ∀ c, ((bern r).map fun o => if o = 1 then b else a) c =
        (if c = b then bern r 1 else 0) + (if c = a then bern r 2 else 0) := by
      intro c
      rw [hmap, tsum_eq_sum (s := {1, 2})]
      · rw [Finset.sum_pair (by norm_num)]
        simp only [show (2 : ℕ) ≠ 1 by norm_num, if_true, if_false]
      · intro o ho
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
        rw [hsupp o ho.1 ho.2]; simp
    have hc : ∀ c, (((bern r).map fun o => if o = 1 then b else a) c).toReal * E.us c =
        (if c = b then (bern r 1).toReal * E.us c else 0) +
          (if c = a then (bern r 2).toReal * E.us c else 0) := by
      intro c
      rw [hb c]
      by_cases hcb : c = b
      · subst hcb; simp [hab, Ne.symm hab]
      · by_cases hca : c = a
        · subst hca; simp [hcb]
        · simp [hcb, hca]
    rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
      bern_one h0 h1, bern_two h0 h1, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_ofReal (by linarith)]

theorem value_tgt (α : ReceiverStrategy Θ A) (h : Hist Θ) (v : ℝ) (π : Θ → ℝ)
    (hα : α h = tgt E v π) :
    (E.uLow π ≤ v → v ≤ E.uBar π → recvValue E α h = v) ∧
      (v < E.uLow π → recvValue E α h = E.uLow π) ∧
      (E.uBar π < v → recvValue E α h = E.uLow π) := by
  have hle := Bridge.uLow_le_uBar E π
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · by_cases h3 : E.uLow π < E.uBar π
    · unfold recvValue; rw [hα]; unfold tgt; rw [if_pos ⟨h1, h2, h3⟩]
      have hd : 0 < E.uBar π - E.uLow π := by linarith
      rw [expect_mix2 E _ _ (div_nonneg (by linarith) hd.le)
        ((div_le_one hd).2 (by linarith)), us_bestU, us_worstU]
      field_simp; ring
    · unfold tgt at hα; rw [if_neg (fun h => h3 h.2.2)] at hα
      rw [recvValue_pure E α h _ hα, us_worstU]; linarith
  · unfold tgt at hα; rw [if_neg (fun h => by linarith [h.1])] at hα
    rw [recvValue_pure E α h _ hα, us_worstU]
  · unfold tgt at hα; rw [if_neg (fun h => by linarith [h.2.1])] at hα
    rw [recvValue_pure E α h _ hα, us_worstU]

end Unb

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 9: the class weight of a play factors as
`prior(θ) · p(t) · likelihood(θ, history) · F(t, history, D)` with `F` independent of the state.
Consequently the weight of a receiver information set within a class is a mixture of naive
likelihood profiles. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the likelihood of the outcomes of a history in state `θ` -/
noncomputable def lik (θ : Θ) (h : Hist Θ) : ENNReal := (h.map fun x => x.1 θ x.2).prod

/-- the strategy probabilities along `ys` after `pre` -/
noncomputable def stratStep (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * stratStep G t (pre ++ [y]) ys

/-- the strategy probabilities along a history -/
noncomputable def stratPath (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * stratStep G t [x0] r

theorem stepProb_eq (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys = lik θ ys * stratStep G t pre ys := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb, stratStep, lik]
  | cons y ys ih =>
    intro pre
    simp only [stepProb, stratStep, ih, lik, List.map_cons, List.prod_cons]
    ring

theorem pathProb_eq (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h = lik θ h * stratPath G t h := by
  cases h with
  | nil => simp [pathProb, stratPath, lik]
  | cons x0 r =>
    simp only [pathProb, stratPath, stepProb_eq, lik, List.map_cons, List.prod_cons]
    ring

/-- the state-free factor of a play's weight -/
noncomputable def stratF (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : ENNReal :=
  stratPath G t hs * (if hs.length ≤ t then G.next t hs none else 1) * G.disclose t hs D

theorem playLaw_factor (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (P : Play Θ)
    (hP : P ∈ feasibleSet p) :
    playLaw E p G P = E.prior P.θ * p P.t * lik P.θ P.hs * stratF G P.t P.hs P.D := by
  rw [playLaw_node E p G P.θ P.t P.hs hP.2.1 hP.2.2.1 P rfl rfl (List.prefix_refl _),
    pathProb_eq, stratF]
  split_ifs with hl
  · rw [nodeLaw_stop G P.θ P.t P.hs hl P rfl rfl rfl]; ring
  · rw [nodeLaw_full G P.θ P.t P.hs (by have := hP.2.2.1; omega) P rfl rfl rfl]; ring

/-- the deviation signature, as a function of the state-free coordinates -/
noncomputable def devsQ (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  prefDevs G t hs ++ stopDevs G t hs ++ discDevs G t hs D

theorem devs_eq (G : SenderStrategy Θ) (P : Play Θ) : devs G P = devsQ G P.t P.hs P.D := rfl

/-- the state-free factor of a play's class weight -/
noncomputable def Fd (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : ENNReal :=
  stratF (forced G (devsQ G t hs D)) t hs D

/-- the state-free part of feasibility -/
def Feas0 (p : PMF ℕ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Prop :=
  p t ≠ 0 ∧ hs ≠ [] ∧ hs.length ≤ t + 1 ∧ D ⊆ Finset.Icc 1 (hs.length - 1)

theorem lik_eq_zero {θ : Θ} {hs : Hist Θ} (h : ¬ ∀ x ∈ hs, x.1 θ x.2 ≠ 0) : lik θ hs = 0 := by
  push_neg at h
  obtain ⟨x, hx, h0⟩ := h
  unfold lik
  rw [List.prod_eq_zero_iff]
  exact List.mem_map.2 ⟨x, hx, h0⟩

/-- sums over plays in a fixed state -/
theorem tsum_play_theta (f : Play Θ → ENNReal) (θ : Θ) :
    ∑' P, {P : Play Θ | P.θ = θ}.indicator f P =
      ∑' q : ℕ × Hist Θ × Finset ℕ, f ⟨θ, q.1, q.2.1, q.2.2⟩ := by
  let e : Play Θ ≃ Θ × (ℕ × Hist Θ × Finset ℕ) :=
    ⟨fun P => (P.θ, P.t, P.hs, P.D), fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩,
      fun P => rfl, fun q => rfl⟩
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  rw [tsum_eq_single θ]
  · refine tsum_congr fun q => ?_
    rw [Set.indicator_of_mem (show e.symm (θ, q) ∈ {P : Play Θ | P.θ = θ} from rfl)]; rfl
  · intro a ha
    refine ENNReal.tsum_eq_zero.2 fun q => ?_
    rw [Set.indicator_of_notMem]
    exact ha

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- **Class weights factor through likelihood profiles.** For a set `X` whose membership (among
plays with outcomes possible in state `θ`) is described by a state-free condition `T`, the weight
of `X ∩ {state θ}` within class `k` is `prior(θ)` times a mixture of the likelihoods `lik θ hs`,
with state-free coefficients. -/
theorem genLex_S_theta (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) (X : Set (Play Θ)) (T : Set (ℕ × Hist Θ × Finset ℕ)) (θ : Θ) (k : K)
    (hX : ∀ q : ℕ × Hist Θ × Finset ℕ, (∀ x ∈ q.2.1, x.1 θ x.2 ≠ 0) →
      ((⟨θ, q.1, q.2.1, q.2.2⟩ : Play Θ) ∈ X ↔ q ∈ T)) :
    (genLex E p G R).S (X ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls k) =
      E.prior θ * ∑' q : ℕ × Hist Θ × Finset ℕ,
        {q : ℕ × Hist Θ × Finset ℕ | q ∈ T ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
            R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = k}.indicator
          (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q := by
  unfold LexData.S
  have h1 : ∀ P, (X ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls k).indicator (genLex E p G R).w P =
      {P : Play Θ | P.θ = θ}.indicator
        (fun P => (X ∩ (genLex E p G R).cls k).indicator (genLex E p G R).w P) P := by
    intro P
    by_cases hθ : P.θ = θ
    · rw [Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ} from hθ)]
      by_cases hm : P ∈ X ∩ (genLex E p G R).cls k
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_inter (Set.mem_inter hm.1 hθ) hm.2)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem]
        exact fun h => hm ⟨h.1.1, h.2⟩
    · rw [Set.indicator_of_notMem (show P ∉ {P : Play Θ | P.θ = θ} from hθ),
        Set.indicator_of_notMem]
      exact fun h => hθ h.1.2
  rw [tsum_congr h1, tsum_play_theta, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  obtain ⟨t, hs, D⟩ := q
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · have hXq := hX (t, hs, D) hpos
    by_cases hm : (⟨θ, t, hs, D⟩ : Play Θ) ∈ X ∩ (genLex E p G R).cls k
    · rw [Set.indicator_of_mem hm]
      have hF : (⟨θ, t, hs, D⟩ : Play Θ) ∈ feasibleSet p := hm.2.1
      have hk := hm.2.2
      rw [Set.indicator_of_mem]
      · show playLaw E p (forced G (devs G _)) _ = _
        rw [playLaw_factor E p _ _ hF]
        simp only [Fd, devs_eq]; ring
      · exact ⟨hXq.1 hm.1, ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hk⟩
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem, mul_zero]
      rintro ⟨hT, hf, hk⟩
      exact hm ⟨hXq.2 hT, ⟨hf.1, hf.2.1, hf.2.2.1, hpos, hf.2.2.2⟩, hk⟩
  · rw [Set.indicator_of_notMem (fun hm => hpos hm.2.1.2.2.2.1)]
    by_cases hq : (t, hs, D) ∈ {q : ℕ × Hist Θ × Finset ℕ | q ∈ T ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = k}
    · rw [Set.indicator_of_mem hq]; simp [lik_eq_zero hpos]
    · rw [Set.indicator_of_notMem hq, mul_zero]

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 10: receiver beliefs from class weights. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- the weight of a set within a class splits over the states -/
theorem LexData.S_split_theta {p : PMF ℕ} (L : LexData Θ K p) (X : Set (Play Θ)) :
    L.S X = ∑ θ, L.S (X ∩ {P | P.θ = θ}) := by
  unfold LexData.S
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun P => ?_
  rw [Finset.sum_eq_single P.θ]
  · by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ X ∩ {P_1 : Play Θ | P_1.θ = P.θ} from ⟨hP, rfl⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (fun h => hP h.1)]
  · intro θ _ hθ
    exact Set.indicator_of_notMem (fun h => hθ h.2.symm) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Receiver beliefs in a lexicographic CPS.** If the first class meeting the receiver set
`h` is `k` and its weight in state `θ` is `prior θ * W θ`, the belief is the normalized
`prior θ * W θ`. -/
theorem LexData.recvBelief_eq {p : PMF ℕ} (L : LexData Θ K p) (prior : Θ → ENNReal) (h : Hist Θ)
    (k : K) (hk : ∃ P ∈ recvInfo p h, L.κ P = k) (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P)
    (W : Θ → ENNReal)
    (hW : ∀ θ, L.S (recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k) = prior θ * W θ) (θ : Θ) :
    recvBelief L.nu p h θ = ((prior θ * W θ) / ∑ θ', prior θ' * W θ').toReal := by
  have hsub : recvInfo p h ∩ feasibleSet p = recvInfo p h :=
    Set.inter_eq_left.2 fun P hP => hP.1
  obtain ⟨P0, hP0, hP0k⟩ := hk
  have hB : (recvInfo p h ∩ feasibleSet p).Nonempty := ⟨P0, hP0, hP0.1⟩
  unfold recvBelief
  rw [L.nu_eq _ _ hB, L.key_eq _ hB k ⟨P0, ⟨hP0, hP0.1⟩, hP0k⟩ (fun P hP => hmin P hP.1),
    hW θ, L.S_split_theta (recvInfo p h ∩ L.cls k)]
  congr 2
  refine Finset.sum_congr rfl fun θ' _ => ?_
  rw [← hW θ']
  congr 1
  ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

theorem lik_toReal (θ : Θ) (h : Hist Θ) :
    (lik θ h).toReal = (h.map fun x => ((x.1 θ) x.2).toReal).prod := by
  induction h with
  | nil => simp [lik]
  | cons x r ih =>
    simp only [lik, List.map_cons, List.prod_cons, ENNReal.toReal_mul] at ih ⊢
    rw [ih]

theorem lik_ne_top (θ : Θ) (h : Hist Θ) : lik θ h ≠ ⊤ := by
  induction h with
  | nil => simp [lik]
  | cons x r ih =>
    simp only [lik, List.map_cons, List.prod_cons] at ih ⊢
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) ih

/-- **Naive receiver beliefs.** If the first class meeting `h` has weight
`prior θ * (lik θ H * c)` in state `θ` (a common positive finite factor `c`), the receiver's belief
at `h` is the naive belief from the history `H`. -/
theorem LexData.recvBelief_naive (E : Environment Θ A) {p : PMF ℕ} (L : LexData Θ K p)
    (h : Hist Θ) (k : K) (hk : ∃ P ∈ recvInfo p h, L.κ P = k)
    (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P) (H : Hist Θ) (c : ENNReal) (hc0 : c ≠ 0)
    (hct : c ≠ ⊤)
    (hW : ∀ θ, L.S (recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k) = E.prior θ * (lik θ H * c))
    (θ : Θ) : recvBelief L.nu p h θ = naiveBelief E H θ := by
  rw [L.recvBelief_eq E.prior h k hk hmin _ hW θ]
  have hfin : ∀ θ, E.prior θ * lik θ H ≠ ⊤ := fun θ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (lik_ne_top θ H)
  have h1 : ∀ θ, E.prior θ * (lik θ H * c) = E.prior θ * lik θ H * c := fun θ => by ring
  simp only [h1]
  rw [← Finset.sum_mul, ENNReal.mul_div_mul_right _ _ hc0 hct, ENNReal.toReal_div,
    ENNReal.toReal_sum (fun θ _ => hfin θ)]
  unfold naiveBelief naiveLik
  simp only [ENNReal.toReal_mul, lik_toReal, Environment.π0]

end Infra

end SelectiveDisclosure


/-! Receiver beliefs of the existence construction: the on-path sets. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

theorem not_offHead {x : Experiment Θ × ℕ} (hx : x.1 = σE) (r : Hist Θ) :
    ¬ OffHead σE (x :: r) := by
  rintro ⟨x', r', h, hne⟩
  simp only [List.cons.injEq] at h
  exact hne (h.1 ▸ hx)

theorem nextU_on {x : Experiment Θ × ℕ} (hx : x.1 = σE) (r : Hist Θ) :
    nextU σE (x :: r) = PMF.pure none := by
  unfold nextU
  rw [if_neg (fun h => not_offHead σE hx r h.1)]

theorem discU_on {x : Experiment Θ × ℕ} (hx : x.1 = σE) (r : Hist Θ) :
    discU E v0 σE cc (x :: r) = PMF.pure ∅ := by
  unfold discU
  rw [dif_neg, dif_neg, if_neg (fun h => not_offHead σE hx r h.1), if_neg (not_offHead σE hx r)]
  · rintro ⟨x', s, h, hne⟩
    simp only [List.cons.injEq] at h
    exact hne (h.1 ▸ hx)
  · rintro ⟨x', g, h, -, hne, -⟩
    simp only [List.cons.injEq] at h
    exact hne (h.1 ▸ hx)

theorem devsQ_on_nil (t : ℕ) {x : Experiment Θ × ℕ} (hx : x.1 = σE) :
    devsQ (sigU E v0 σE cc) t [x] ∅ = [] := by
  simp only [devsQ, prefDevs, expDevs, stopDevs, discDevs, sigU, hx, nextU_on σE hx,
    discU_on E v0 σE cc hx]
  simp [PMF.pure_apply]

theorem devsQ_on_eq {t : ℕ} {x : Experiment Θ × ℕ} (hx : x.1 = σE) {hs : Hist Θ} {D : Finset ℕ}
    (hd : disclosed hs D = [x]) (h0 : devsQ (sigU E v0 σE cc) t hs D = []) :
    hs = [x] ∧ D = ∅ := by
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => simp [disclosed] at hd
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : y = x := by simp only [disclosed, List.cons.injEq] at hd; exact hd.1
  subst hy
  simp only [devsQ, List.append_eq_nil_iff] at h0
  obtain ⟨⟨hp, -⟩, hdd⟩ := h0
  have hr : r = [] := by
    cases r with
    | nil => rfl
    | cons z r' =>
      exfalso
      simp only [prefDevs, expDevs, List.append_eq_nil_iff] at hp
      have := hp.2.1
      simp only [sigU, nextU_on σE hx, PMF.pure_apply] at this
      simp at this
  subst hr
  refine ⟨rfl, ?_⟩
  simp only [discDevs, sigU, discU_on E v0 σE cc hx] at hdd
  by_contra hD
  simp [PMF.pure_apply, hD] at hdd

theorem Fd_on (t : ℕ) {x : Experiment Θ × ℕ} (hx : x.1 = σE) :
    Fd (sigU E v0 σE cc) t [x] ∅ = 1 := by
  rw [Fd, devsQ_on_nil E v0 σE cc t hx, forced_nil]
  simp only [stratF, stratPath, stratStep, sigU, hx, nextU_on σE hx, discU_on E v0 σE cc hx]
  split_ifs <;> simp

/-- the weight of the on-path set `[x]` in its first class -/
theorem S_on (p : PMF ℕ) {x : Experiment Θ × ℕ} (hx : x.1 = σE) (θ : Θ) :
    (genLex E p (sigU E v0 σE cc) (rank Θ)).S
      (recvInfo p [x] ∩ {P | P.θ = θ} ∩ (genLex E p (sigU E v0 σE cc) (rank Θ)).cls
        (key 0 ([] : Sig Θ))) = E.prior θ * (lik θ [x] * 1) := by
  rw [show key 0 ([] : Sig Θ) = (rank Θ).κ' 0 [] from rfl]
  rw [genLex_S_theta E p _ (rank Θ) (recvInfo p [x])
    {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x]} θ _ ?hX]
  case hX =>
    intro q hpos
    constructor
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
  congr 1
  have hsupp : Function.support (fun q : ℕ × Hist Θ × Finset ℕ =>
      {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x]} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        (rank Θ).κ' q.1 (devsQ (sigU E v0 σE cc) q.1 q.2.1 q.2.2) = (rank Θ).κ' 0 []}.indicator
        (fun q => p q.1 * lik θ q.2.1 * Fd (sigU E v0 σE cc) q.1 q.2.1 q.2.2) q) ⊆
      Set.range (fun t : ℕ => (t, [x], (∅ : Finset ℕ))) := by
    intro q hq
    by_contra hn
    apply hq
    apply Set.indicator_of_notMem
    rintro ⟨⟨-, hd⟩, -, hk⟩
    have h0 := (rank Θ).inj _ _ _ _ hk
    obtain ⟨h1, h2⟩ := devsQ_on_eq E v0 σE cc hx hd h0
    exact hn ⟨q.1, by ext <;> simp [h1, h2]⟩
  rw [← Function.Injective.tsum_eq (fun a b h => by simpa using h) hsupp]
  have : ∀ t : ℕ, {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x]} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        (rank Θ).κ' q.1 (devsQ (sigU E v0 σE cc) q.1 q.2.1 q.2.2) = (rank Θ).κ' 0 []}.indicator
        (fun q => p q.1 * lik θ q.2.1 * Fd (sigU E v0 σE cc) q.1 q.2.1 q.2.2) (t, [x], ∅) =
        p t * lik θ [x] := by
    intro t
    by_cases hpt : p t = 0
    · rw [hpt, zero_mul]
      exact Set.indicator_of_notMem (fun h => h.2.1.1 hpt) _
    · have hF : Feas0 p t [x] ∅ := ⟨hpt, by simp, by simp, by simp⟩
      rw [Set.indicator_of_mem]
      · simp only [Fd_on E v0 σE cc t hx, mul_one]
      · refine ⟨⟨hF, by simp [disclosed]⟩, hF, ?_⟩
        show (rank Θ).κ' t (devsQ (sigU E v0 σE cc) t [x] ∅) = (rank Θ).κ' 0 []
        rw [devsQ_on_nil E v0 σE cc t hx]
        exact (rank Θ).share t 0 [] (by simp)
  simp only [this]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, mul_one]

/-- **On-path beliefs.** At the on-path receiver set `[x]` (`x` from the equilibrium experiment),
the receiver's belief is the naive (Bayes) posterior. -/
theorem recvBelief_on (p : PMF ℕ) {x : Experiment Θ × ℕ} (hx : x.1 = σE)
    (hne : (recvInfo p [x]).Nonempty) (θ : Θ) :
    recvBelief (genLex E p (sigU E v0 σE cc) (rank Θ)).nu p [x] θ = naiveBelief E [x] θ := by
  refine (genLex E p (sigU E v0 σE cc) (rank Θ)).recvBelief_naive E [x] (key 0 ([] : Sig Θ)) ?_ ?_ [x] 1
    one_ne_zero ENNReal.one_ne_top (S_on E v0 σE cc p hx) θ
  · obtain ⟨P, hP⟩ := hne
    refine ⟨⟨P.θ, P.t, [x], ∅⟩, ⟨⟨hP.1.1, by simp, by simp, ?_, by simp⟩, by simp [disclosed]⟩, ?_⟩
    · intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      have h1 := hP.1.2.2.2.1
      have h2 := hP.2
      obtain ⟨z, r, hz⟩ : ∃ z r, P.hs = z :: r := by
        cases hh : P.hs with
        | nil => exact absurd hh hP.1.2.1
        | cons z r => exact ⟨z, r, rfl⟩
      rw [hz] at h2 h1
      simp only [disclosed, List.cons.injEq] at h2
      rw [← h2.1]
      exact h1 z (by simp)
    · show (rank Θ).κ' P.t (devsQ (sigU E v0 σE cc) P.t [x] ∅) = key 0 []
      rw [devsQ_on_nil E v0 σE cc P.t hx]
      exact (rank Θ).share P.t 0 [] (by simp)
  · intro P hP
    show (rank Θ).κ' 0 [] ≤ (rank Θ).κ' P.t (devs (sigU E v0 σE cc) P)
    rw [(rank Θ).share 0 P.t [] (by simp)]
    rcases eq_or_ne (devs (sigU E v0 σE cc) P) [] with h0 | h0
    · rw [h0]
    · have := (rank Θ).mono P.t [] _ h0
      simp only [List.nil_append] at this
      exact this.le

end Unb

end SelectiveDisclosure


/-! Receiver beliefs of the existence construction: the off-path head sets `[x']`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

theorem decode_code (θ : Θ) : decode E (code θ) = θ := by
  unfold decode
  have h : ∃ θ', code θ' = code θ := ⟨θ, rfl⟩
  rw [dif_pos h]
  exact code_inj (Classical.choose_spec h)

theorem mixD_empty {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : mixD c ∅ = ENNReal.ofReal c := by
  unfold mixD
  rw [PMF.map_apply]
  rw [tsum_eq_single 1]
  · simp [bern_one h0 h1]
  · intro o ho
    simp [ho]

theorem disc_single_one (G : SenderStrategy Θ) (hwf : WellFormed G) (t : ℕ)
    (x : Experiment Θ × ℕ) : G.disclose t [x] ∅ = 1 := by
  rw [PMF.apply_eq_one_iff]
  ext D
  simp only [PMF.mem_support_iff, Set.mem_singleton_iff]
  constructor
  · intro hD
    have := hwf t [x] D hD
    simp only [List.length_singleton, Nat.sub_self] at this
    ext i; simp only [Finset.notMem_empty, iff_false]
    intro hi; have := this hi; simp at this <;> omega
  · rintro rfl
    intro h0
    have hs : ∑' D, G.disclose t [x] D = 1 := PMF.tsum_coe _
    rw [ENNReal.tsum_eq_zero.2] at hs
    · exact zero_ne_one hs
    · intro D
      by_contra hD
      have := hwf t [x] D hD
      simp only [List.length_singleton, Nat.sub_self] at this
      have hD0 : D = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi; have := this hi; simp at this <;> omega
      exact hD (hD0 ▸ h0)

theorem offHead_cons {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (r : Hist Θ) :
    OffHead σE (x' :: r) := ⟨x', r, rfl, hx⟩

theorem nextU_head {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x']) :
    nextU σE [x'] = PMF.pure (some revE) := by
  unfold nextU; rw [if_pos ⟨offHead_cons σE hx [], hnr⟩]

theorem nextU_rev {h : Hist Θ} (hr : Revealed h) : nextU σE h = PMF.pure none := by
  unfold nextU; rw [if_neg (fun h' => h'.2 hr)]

theorem revealed_rev {x' : Experiment Θ × ℕ} {θ : Θ} (hθ : x'.1 θ x'.2 ≠ 0) :
    Revealed [x', (revE, code θ)] := by
  refine ⟨θ, ?_⟩
  ext θ'
  simp only [Finset.mem_singleton, mem_St, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨-, h⟩; exact code_inj (revE_ne h).symm
  · rintro rfl; exact ⟨hθ, by simp [revE, PMF.pure_apply]⟩

theorem discU_main {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (s : ℕ) :
    discU E v0 σE cc [x', (revE, s)] = mixD (cc x' (decode E s)) := by
  unfold discU
  have hm : ∃ x'' s', [x', (revE, s)] = [x'', (revE, s')] ∧ x''.1 ≠ σE := ⟨x', s, rfl, hx⟩
  rw [dif_neg, dif_pos hm]
  · obtain ⟨h, -⟩ := Classical.choose_spec (Classical.choose_spec hm)
    revert h
    generalize Classical.choose (Classical.choose_spec hm) = b
    generalize Classical.choose hm = a
    intro h
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
    rw [← h.1, ← h.2]
  · rintro ⟨x'', g, h, hg, -⟩
    have := congrArg List.length h
    simp only [List.length_cons, List.length_append, List.length_singleton] at this
    have := List.length_pos_iff.2 hg
    omega

theorem disclosed_two' (x y : Experiment Θ × ℕ) (D : Finset ℕ) :
    disclosed [x, y] D = if 1 ∈ D then [x, y] else [x] := by
  by_cases h : 1 ∈ D <;> simp [disclosed, h]

theorem init_off {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) :
    (sigU E v0 σE cc).init x'.1 = 0 := by
  simp [sigU, PMF.pure_apply, hx]

theorem devsQ_head0 {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) :
    devsQ (sigU E v0 σE cc) 0 [x'] ∅ = [(0, SAct.exp x'.1)] := by
  have h1 := disc_single_one _ (sigU_wf E v0 σE cc) 0 x'
  simp only [devsQ, prefDevs, expDevs, stopDevs, discDevs, init_off E v0 σE cc hx, h1]
  simp

theorem Fd_head0 {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) :
    Fd (sigU E v0 σE cc) 0 [x'] ∅ = 1 := by
  rw [Fd, devsQ_head0 E v0 σE cc hx]
  have hi : (forced (sigU E v0 σE cc) [(0, SAct.exp x'.1)]).init = PMF.pure x'.1 :=
    forced_init_exp _ _ _ (by simp) (by simp)
  have hd : (forced (sigU E v0 σE cc) [(0, SAct.exp x'.1)]).disclose 0 [x'] =
      (sigU E v0 σE cc).disclose 0 [x'] := forced_disc_of _ _ _ _ (by simp)
  simp only [stratF, stratPath, stratStep, hi, hd, disc_single_one _ (sigU_wf E v0 σE cc) 0 x']
  simp

variable {E v0 σE cc} in
theorem devsQ_main {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x']) {θ : Θ}
    (hθ : x'.1 θ x'.2 ≠ 0) (t : ℕ) (hc0 : 0 < cc x' θ) (hc1 : cc x' θ ≤ 1) :
    devsQ (sigU E v0 σE cc) t [x', (revE, code θ)] ∅ = [(0, SAct.exp x'.1)] := by
  have hn1 : (sigU E v0 σE cc).next t [x'] = PMF.pure (some revE) := nextU_head σE hx hnr
  have hn2 : (sigU E v0 σE cc).next t [x', (revE, code θ)] = PMF.pure none :=
    nextU_rev σE (revealed_rev hθ)
  have hd : (sigU E v0 σE cc).disclose t [x', (revE, code θ)] ∅ = ENNReal.ofReal (cc x' θ) := by
    show discU E v0 σE cc _ ∅ = _
    rw [discU_main E v0 σE cc hx, decode_code, mixD_empty hc0.le hc1]
  have hd' : ENNReal.ofReal (cc x' θ) ≠ 0 := by simpa using hc0
  simp only [devsQ, prefDevs, expDevs, stopDevs, discDevs, init_off E v0 σE cc hx, hn1, hn2, hd,
    hd']
  simp [PMF.pure_apply]

variable {E v0 σE cc} in
theorem Fd_main {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x']) {θ : Θ}
    (hθ : x'.1 θ x'.2 ≠ 0) (t : ℕ) (hc0 : 0 < cc x' θ) (hc1 : cc x' θ ≤ 1) :
    Fd (sigU E v0 σE cc) t [x', (revE, code θ)] ∅ = ENNReal.ofReal (cc x' θ) := by
  rw [Fd, devsQ_main hx hnr hθ t hc0 hc1]
  set G := sigU E v0 σE cc
  have hi : (forced G [(0, SAct.exp x'.1)]).init = PMF.pure x'.1 :=
    forced_init_exp _ _ _ (by simp) (by simp)
  have hn1 : (forced G [(0, SAct.exp x'.1)]).next t [x'] = PMF.pure (some revE) := by
    rw [forced_next_of _ _ _ _ (by simp)]; exact nextU_head σE hx hnr
  have hn2 : (forced G [(0, SAct.exp x'.1)]).next t [x', (revE, code θ)] = PMF.pure none := by
    rw [forced_next_of _ _ _ _ (by simp)]; exact nextU_rev σE (revealed_rev hθ)
  have hd : (forced G [(0, SAct.exp x'.1)]).disclose t [x', (revE, code θ)] ∅ =
      ENNReal.ofReal (cc x' θ) := by
    rw [forced_disc_of _ _ _ _ (by simp)]
    show discU E v0 σE cc _ ∅ = _
    rw [discU_main E v0 σE cc hx, decode_code, mixD_empty hc0.le hc1]
  simp only [stratF, stratPath, stratStep, hi, hn1, hn2, hd, List.singleton_append,
    List.cons_append, List.nil_append]
  split_ifs <;> simp

variable {E v0 σE cc} in
theorem classify_head {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x']) {θ : Θ}
    {p : PMF ℕ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ} (hF : Feas0 p t hs D)
    (hd : disclosed hs D = [x']) (hdev : devsQ (sigU E v0 σE cc) t hs D = [(0, SAct.exp x'.1)])
    (hpos : ∀ y ∈ hs, y.1 θ y.2 ≠ 0) :
    (t = 0 ∧ hs = [x'] ∧ D = ∅) ∨ (1 ≤ t ∧ hs = [x', (revE, code θ)] ∧ D = ∅) := by
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => exact absurd rfl hF.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : y = x' := by simp only [disclosed, List.cons.injEq] at hd; exact hd.1
  subst hy
  set G := sigU E v0 σE cc
  have hdev' := hdev
  have hi0 : G.init y.1 = 0 := init_off E v0 σE cc hx
  simp only [devsQ, prefDevs, hi0, if_true, List.singleton_append,
    List.cons_append, List.cons.injEq, true_and, List.append_eq_nil_iff] at hdev'
  obtain ⟨⟨he, hst⟩, hdd⟩ := hdev'
  cases r with
  | nil =>
    left
    have hD : D = ∅ := by
      have := hF.2.2.2
      simp only [List.length_singleton, Nat.sub_self] at this
      ext i; simp only [Finset.notMem_empty, iff_false]
      intro hi; have := this hi; simp at this <;> omega
    refine ⟨?_, rfl, hD⟩
    by_contra ht
    simp only [stopDevs, List.length_singleton] at hst
    rw [if_pos ⟨by omega, by
      show nextU σE [y] none = 0
      rw [nextU_head σE hx hnr]; simp [PMF.pure_apply]⟩] at hst
    simp at hst
  | cons z r' =>
    right
    simp only [expDevs, List.append_eq_nil_iff] at he
    obtain ⟨hz, hr'⟩ := he
    have hz1 : z.1 = revE := by
      by_contra hne
      have : G.next t [y] (some z.1) = 0 := by
        show nextU σE [y] (some z.1) = 0
        rw [nextU_head σE hx hnr]; simpa [PMF.pure_apply] using hne
      rw [if_pos this] at hz; simp at hz
    have hθy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
    have hz2 : z.2 = code θ := by
      have := hpos z (by simp)
      rw [hz1] at this
      exact revE_ne this
    have hzeq : z = (revE, code θ) := Prod.ext hz1 hz2
    subst hzeq
    have hr'0 : r' = [] := by
      cases r' with
      | nil => rfl
      | cons w r'' =>
        exfalso
        simp only [List.singleton_append, List.cons_append, expDevs, List.append_eq_nil_iff] at hr'
        have : G.next t [y, (revE, code θ)] (some w.1) = 0 := by
          show nextU σE [y, (revE, code θ)] (some w.1) = 0
          rw [nextU_rev σE (revealed_rev hθy)]; simp [PMF.pure_apply]
        have h1 := hr'.1
        simp only [List.nil_append, List.singleton_append] at h1
        rw [if_pos this] at h1; simp at h1
    subst hr'0
    have hlen := hF.2.2.1
    simp only [List.length_cons, List.length_nil] at hlen
    refine ⟨by omega, rfl, ?_⟩
    rw [disclosed_two'] at hd
    have h1 : 1 ∉ D := by
      intro h1; rw [if_pos h1] at hd; simp at hd
    have := hF.2.2.2
    simp only [List.length_cons, List.length_nil] at this
    ext i; simp only [Finset.notMem_empty, iff_false]
    intro hi
    have := this hi; simp at this
    have : i = 1 := by omega
    exact h1 (this ▸ hi)

theorem lik_cons (θ : Θ) (x : Experiment Θ × ℕ) (r : Hist Θ) :
    lik θ (x :: r) = x.1 θ x.2 * lik θ r := by simp [lik]

theorem sum_ne_zero_types (p : PMF ℕ) : ∑' t, (if t = 0 then 0 else p t) = 1 - p 0 := by
  have h := ENNReal.tsum_eq_add_tsum_ite (f := fun t => p t) 0
  rw [PMF.tsum_coe] at h
  refine ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top p 0) ?_
  rw [add_comm]; convert h.symm

/-- the weight of the off-path head set `[x']` in state `θ`, in its first class -/
theorem S_head (p : PMF ℕ) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])
    (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1) (θ : Θ) :
    (genLex E p (sigU E v0 σE cc) (rank Θ)).S
      (recvInfo p [x'] ∩ {P | P.θ = θ} ∩ (genLex E p (sigU E v0 σE cc) (rank Θ)).cls
        (key 0 [(0, SAct.exp x'.1)])) =
      E.prior θ * (lik θ [x'] * (p 0 + (1 - p 0) * ENNReal.ofReal (cc x' θ))) := by
  set G := sigU E v0 σE cc
  rw [show key 0 [(0, SAct.exp x'.1)] = (rank Θ).κ' 0 [(0, SAct.exp x'.1)] from rfl]
  rw [genLex_S_theta E p _ (rank Θ) (recvInfo p [x'])
    {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x']} θ _ ?hX]
  case hX =>
    intro q hpos
    constructor
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
  congr 1
  set Z := {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x']} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        (rank Θ).κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = (rank Θ).κ' 0 [(0, SAct.exp x'.1)]} with hZ
  by_cases hθ : x'.1 θ x'.2 = 0
  · have hL : lik θ [x'] = 0 := by simp [lik, hθ]
    rw [hL, zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun q => ?_
    by_cases hq : q ∈ Z
    · rw [Set.indicator_of_mem hq]
      obtain ⟨y, r, hy⟩ : ∃ y r, q.2.1 = y :: r := by
        cases hh : q.2.1 with
        | nil => exact absurd hh hq.2.1.2.1
        | cons y r => exact ⟨y, r, rfl⟩
      have hd := hq.1.2
      rw [hy] at hd
      simp only [disclosed, List.cons.injEq] at hd
      simp only [hy, lik_cons, hd.1, hθ, zero_mul, mul_zero]
    · exact Set.indicator_of_notMem hq _
  let i : ℕ → ℕ × Hist Θ × Finset ℕ := fun t =>
    if t = 0 then (0, [x'], ∅) else (t, [x', (revE, code θ)], ∅)
  have hi1 : ∀ t, (i t).1 = t := by intro t; by_cases h : t = 0 <;> simp [i, h]
  have hinj : Function.Injective i := fun a b h => by rw [← hi1 a, ← hi1 b, h]
  have hsupp : Function.support (fun q => Z.indicator
      (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q) ⊆ Set.range i := by
    intro q hq
    have hq' : q ∈ Z := by
      by_contra hn; exact hq (Set.indicator_of_notMem hn _)
    have hlik : lik θ q.2.1 ≠ 0 := by
      intro h0; apply hq; simp only [Set.indicator_of_mem hq', h0, mul_zero, zero_mul]
    have hpos : ∀ y ∈ q.2.1, y.1 θ y.2 ≠ 0 := by
      by_contra hn; exact hlik (lik_eq_zero hn)
    have hdev := (rank Θ).inj _ _ _ _ hq'.2.2
    rcases classify_head hx hnr hq'.2.1 hq'.1.2 hdev hpos with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨0, by simp only [i, if_true]; ext <;> simp [h1, h2, h3]⟩
    · exact ⟨q.1, by simp only [i, if_neg (show q.1 ≠ 0 by omega)]; ext <;> simp [h2, h3]⟩
  rw [← Function.Injective.tsum_eq hinj hsupp]
  have hval : ∀ t, Z.indicator (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) (i t) =
      if t = 0 then p 0 * lik θ [x'] else p t * lik θ [x'] * ENNReal.ofReal (cc x' θ) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [i, if_true]
      by_cases hp : p 0 = 0
      · rw [hp, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      · have hF : Feas0 p 0 [x'] ∅ := ⟨hp, by simp, by simp, by simp⟩
        rw [Set.indicator_of_mem (show ((0 : ℕ), [x'], (∅ : Finset ℕ)) ∈ Z from
          ⟨⟨hF, by simp [disclosed]⟩, hF, by
          show (rank Θ).κ' 0 (devsQ G 0 [x'] ∅) = _
          rw [devsQ_head0 E v0 σE cc hx]⟩)]
        rw [show Fd G 0 [x'] ∅ = 1 from Fd_head0 E v0 σE cc hx, mul_one]
    · simp only [i, if_neg ht]
      by_cases hp : p t = 0
      · rw [hp, zero_mul, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      have hF : Feas0 p t [x', (revE, code θ)] ∅ :=
        ⟨hp, by simp, by simp; omega, by simp⟩
      have hLik : lik θ [x', (revE, code θ)] = lik θ [x'] := by
        simp [lik, revE, PMF.pure_apply]
      rcases (hc θ).1.lt_or_eq with hc0 | hc0
      · rw [Set.indicator_of_mem (show (t, [x', (revE, code θ)], (∅ : Finset ℕ)) ∈ Z from
          ⟨⟨hF, by simp [disclosed]⟩, hF, by
          show (rank Θ).κ' t (devsQ G t [x', (revE, code θ)] ∅) = _
          rw [devsQ_main hx hnr hθ t hc0 (hc θ).2]
          exact (rank Θ).share t 0 _ (by simp)⟩)]
        rw [show Fd G t [x', (revE, code θ)] ∅ = ENNReal.ofReal (cc x' θ) from
          Fd_main hx hnr hθ t hc0 (hc θ).2, hLik]
      · rw [← hc0, ENNReal.ofReal_zero, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨-, -, hk⟩
        have hdev := (rank Θ).inj _ _ _ _ hk
        have hd0 : G.disclose t [x', (revE, code θ)] ∅ = 0 := by
          show discU E v0 σE cc _ ∅ = _
          rw [discU_main E v0 σE cc hx, decode_code, ← hc0, mixD_empty le_rfl zero_le_one,
            ENNReal.ofReal_zero]
        have : discDevs G t [x', (revE, code θ)] ∅ ≠ [] := by
          unfold discDevs; rw [if_pos hd0]; simp
        apply this
        have hl := congrArg List.length hdev
        simp only [devsQ, List.length_append, List.length_singleton] at hl
        exact List.length_eq_zero_iff.1 (by
          have : (prefDevs G t [x', (revE, code θ)]).length ≥ 1 := by
            have hi0 : G.init x'.1 = 0 := init_off E v0 σE cc hx
            simp only [prefDevs, hi0]; simp
          omega)
  refine (tsum_congr hval).trans ?_
  rw [ENNReal.tsum_eq_add_tsum_ite 0]
  simp only [if_true]
  trans p 0 * lik θ [x'] + (∑' t : ℕ, (if t = 0 then 0 else p t)) *
    (lik θ [x'] * ENNReal.ofReal (cc x' θ))
  · congr 1
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun t => by by_cases ht : t = 0 <;> simp [ht, mul_assoc]
  rw [sum_ne_zero_types]
  ring

/-- the receiver's belief at the off-path head set `[x']`, as a function of the concealment
probabilities `c` (clamped to `[0,1]`, so that it is continuous everywhere) -/
noncomputable def betaH (p0 : ℝ) (x' : Experiment Θ × ℕ) (c : Θ → ℝ) (θ : Θ) : ℝ :=
  naiveLik E [x'] θ * (p0 + (1 - p0) * max 0 (min 1 (c θ))) /
    ∑ θ', naiveLik E [x'] θ' * (p0 + (1 - p0) * max 0 (min 1 (c θ')))

theorem devs_head {p : PMF ℕ} {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {P : Play Θ}
    (hP : P ∈ recvInfo p [x']) : ∃ l, devs (sigU E v0 σE cc) P = [(0, SAct.exp x'.1)] ++ l := by
  obtain ⟨y, r, hy⟩ : ∃ y r, P.hs = y :: r := by
    cases hh : P.hs with
    | nil => exact absurd hh hP.1.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hd := hP.2
  rw [hy] at hd
  simp only [disclosed, List.cons.injEq] at hd
  rw [hd.1] at hy
  have hi0 : (sigU E v0 σE cc).init x'.1 = 0 := init_off E v0 σE cc hx
  refine ⟨expDevs (sigU E v0 σE cc) P.t [x'] r ++ stopDevs (sigU E v0 σE cc) P.t P.hs ++
    discDevs (sigU E v0 σE cc) P.t P.hs P.D, ?_⟩
  rw [devs, hy, prefDevs, hi0, if_pos rfl]
  simp only [List.append_assoc]

/-- **Belief at the off-path head set.** With `p 0 ≠ 0`, at a non-revealing off-path head set
`[x']` the receiver's belief is `betaH` of the concealment probabilities. -/
theorem recvBelief_head (p : PMF ℕ) (hp0 : p 0 ≠ 0) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE)
    (hnr : ¬ Revealed [x']) (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
    (hne : (recvInfo p [x']).Nonempty) (θ : Θ) :
    recvBelief (genLex E p (sigU E v0 σE cc) (rank Θ)).nu p [x'] θ =
      betaH E (p 0).toReal x' (cc x') θ := by
  set G := sigU E v0 σE cc
  set W : Θ → ENNReal := fun θ => lik θ [x'] * (p 0 + (1 - p 0) * ENNReal.ofReal (cc x' θ))
  rw [(genLex E p G (rank Θ)).recvBelief_eq E.prior [x'] (key 0 [(0, SAct.exp x'.1)]) ?hk ?hmin W
    (S_head E v0 σE cc p hx hnr hc) θ]
  case hk =>
    obtain ⟨P, hP⟩ := hne
    have hy : x' ∈ P.hs := by
      obtain ⟨y, r, hy⟩ : ∃ y r, P.hs = y :: r := by
        cases hh : P.hs with
        | nil => exact absurd hh hP.1.2.1
        | cons y r => exact ⟨y, r, rfl⟩
      have hd := hP.2
      rw [hy] at hd ⊢
      simp only [disclosed, List.cons.injEq] at hd
      simp [hd.1]
    refine ⟨⟨P.θ, 0, [x'], ∅⟩, ⟨⟨hp0, by simp, by simp, ?_, by simp⟩, by simp [disclosed]⟩, ?_⟩
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact hP.1.2.2.2.1 _ hy
    · show (rank Θ).κ' 0 (devsQ G 0 [x'] ∅) = _
      rw [devsQ_head0 E v0 σE cc hx]; rfl
  case hmin =>
    intro P hP
    obtain ⟨l, hl⟩ := devs_head E v0 σE cc hx hP
    show (rank Θ).κ' 0 _ ≤ (rank Θ).κ' P.t (devs G P)
    rw [hl, (rank Θ).share 0 P.t _ (by simp)]
    rcases eq_or_ne l [] with h0 | h0
    · rw [h0, List.append_nil]
    · exact ((rank Θ).mono _ _ _ h0).le
  have hp1 : p 0 ≤ 1 := PMF.coe_le_one p 0
  have hfin : ∀ θ, E.prior θ * W θ ≠ ⊤ := by
    intro θ
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (lik_ne_top θ _) ?_)
    exact ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.mul_ne_top
      (ENNReal.sub_ne_top ENNReal.one_ne_top) ENNReal.ofReal_ne_top⟩
  have hreal : ∀ θ, (E.prior θ * W θ).toReal =
      naiveLik E [x'] θ * ((p 0).toReal + (1 - (p 0).toReal) * max 0 (min 1 (cc x' θ))) := by
    intro θ
    have hm : max 0 (min 1 (cc x' θ)) = cc x' θ := by
      rw [min_eq_right (hc θ).2, max_eq_right (hc θ).1]
    simp only [W, ENNReal.toReal_mul, lik_toReal, naiveLik, Environment.π0, hm]
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top
      (ENNReal.sub_ne_top ENNReal.one_ne_top) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hp1 ENNReal.one_ne_top, ENNReal.toReal_ofReal (hc θ).1,
      ENNReal.toReal_one]
    ring
  rw [ENNReal.toReal_div, ENNReal.toReal_sum (fun θ _ => hfin θ), betaH, hreal]
  simp only [hreal]

end Unb

end SelectiveDisclosure


/-! Footnote 10(b): in monotone environments strong credibility is credibility. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem uLow_le_us (E : Environment Θ A) {π : Θ → ℝ} {a : A} (ha : a ∈ E.Astar π) :
    E.uLow π ≤ E.us a :=
  csInf_le ((Set.toFinite _).image _ |>.bddBelow) ⟨a, ha, rfl⟩

theorem uLow_mem [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) :
    ∃ a ∈ E.Astar π, E.us a = E.uLow π := by
  have hne : (E.us '' E.Astar π).Nonempty := (astar_nonempty E π).image _
  obtain ⟨a, ha, h⟩ := hne.csInf_mem ((Set.toFinite _).image E.us)
  exact ⟨a, ha, h⟩

theorem single_mem_simplex (θ : Θ) : (Pi.single θ 1 : Θ → ℝ) ∈ stdSimplex ℝ Θ := by
  refine ⟨fun θ' => ?_, ?_⟩
  · by_cases h : θ' = θ
    · subst h; simp
    · simp [Pi.single_apply, h]
  · simp

theorem uState_eq [Nonempty A] (E : Environment Θ A) {θ : Θ} {a : A}
    (ha : E.Astar (Pi.single θ 1) = {a}) : E.uState θ = E.us a :=
  (uLow_eq_uBar_of_single E ha).2

theorem footnote10b [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1)
    (hmono : E.IsMonotone) (π : Θ → ℝ) (hπ : π ∈ stdSimplex ℝ Θ) :
    E.StronglyCredible π ↔ E.Credible π := by
  constructor
  · -- strong credibility at the degenerate beliefs
    intro hs θ hθ
    obtain ⟨a, ha⟩ := astar_single E hA1 θ
    have h1 := hs (Pi.single θ 1) (single_mem_simplex θ) (fun θ' h' => by
      by_cases hh : θ' = θ
      · subst hh; exact hθ
      · simp [Pi.single_apply, hh] at h')
    rw [(uLow_eq_uBar_of_single E ha).1] at h1
    rw [uState_eq E ha]; exact h1
  · -- the strong set order argument
    intro hc π' hπ' hsupp
    obtain ⟨oΘ, oA, hinjΘ, hinjA, husmono, hid⟩ := hmono
    -- the top state of `supp π'`
    have hne : (Finset.univ.filter fun θ => 0 < π' θ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have h0 : ∀ θ, π' θ = 0 := fun θ => le_antisymm (not_lt.1 (h (Finset.mem_univ θ)))
        (hπ'.1 θ)
      have := hπ'.2
      simp [h0] at this
    obtain ⟨θm, hθm, hmax⟩ := Finset.exists_max_image _ oΘ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθm hmax
    obtain ⟨a', ha'⟩ := astar_single E hA1 θm
    have hcred := hc θm (hsupp θm hθm)
    rw [uState_eq E ha'] at hcred
    refine le_trans ?_ hcred
    obtain ⟨a, haA, hua⟩ := uLow_mem E π'
    rw [← hua]
    rcases lt_trichotomy (oA a) (oA a') with hlt | heq | hgt
    · exact (husmono a a' hlt).le
    · rw [hinjA heq]
    · -- `a'` is also optimal at `π'`
      have ha'opt : ∀ b, E.ur θm b ≤ E.ur θm a' := by
        intro b
        have hb : a' ∈ E.Astar (Pi.single θm 1) := by rw [ha']; rfl
        have := hb b
        simpa [Environment.recvPayoff, Pi.single_apply] using this
      have hdiff : ∀ θ, 0 < π' θ → E.ur θ a - E.ur θ a' ≤ E.ur θm a - E.ur θm a' := by
        intro θ hθ
        rcases eq_or_ne θ θm with rfl | hne'
        · exact le_rfl
        · have hle := hmax θ hθ
          have hlt : oΘ θ < oΘ θm := lt_of_le_of_ne hle (fun h => hne' (hinjΘ h))
          exact (hid θ θm a' a hlt hgt).le
      have hpay : E.recvPayoff π' a ≤ E.recvPayoff π' a' := by
        unfold Environment.recvPayoff
        have : ∑ θ, π' θ * E.ur θ a - ∑ θ, π' θ * E.ur θ a' ≤ E.ur θm a - E.ur θm a' := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ θ, (π' θ * E.ur θ a - π' θ * E.ur θ a')
              ≤ ∑ θ, π' θ * (E.ur θm a - E.ur θm a') := by
                refine Finset.sum_le_sum fun θ _ => ?_
                rw [← mul_sub]
                rcases (hπ'.1 θ).lt_or_eq with hθ | hθ
                · exact mul_le_mul_of_nonneg_left (hdiff θ hθ) hθ.le
                · rw [← hθ]; simp
            _ = E.ur θm a - E.ur θm a' := by rw [← Finset.sum_mul, hπ'.2, one_mul]
        linarith [ha'opt a]
      have ha'A : a' ∈ E.Astar π' := fun b => (haA b).trans hpay
      rw [hua]; exact uLow_le_us E ha'A

end Infra

end SelectiveDisclosure


/-! Actual versus designed values of the off-path receiver sets. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A)

theorem simplex_single {θ : Θ} {μ : Θ → ℝ} (h : SuppIn {θ} μ) : μ = Pi.single θ 1 := by
  obtain ⟨⟨h0, h1⟩, hs⟩ := h
  have hz : ∀ θ', θ' ≠ θ → μ θ' = 0 := fun θ' hθ' => by
    by_contra hc; have := hs θ' hc; simp at this; exact hθ' this
  have hθ : μ θ = 1 := by
    rw [← h1, Finset.sum_eq_single θ (fun b _ hb => hz b hb) (by simp)]
  funext θ'
  by_cases h : θ' = θ
  · subst h; simp [hθ]
  · simp [h, hz θ' h]

theorem uLow_single (hA1 : E.Assumption1) (θ : Θ) :
    E.uLow (Pi.single θ 1) = E.uState θ := by
  obtain ⟨a, ha⟩ := astar_single E hA1 θ
  rw [(uLow_eq_uBar_of_single E ha).1, uState_eq E ha]

theorem suppIn_mono {S T : Finset Θ} (hST : S ⊆ T) {μ : Θ → ℝ} (h : SuppIn S μ) : SuppIn T μ :=
  ⟨h.1, fun θ hθ => hST (h.2 θ hθ)⟩

theorem muB_spec {v : ℝ} {S : Finset Θ} (h1 : ¬ Case1 E v S) (h2 : ¬ Case2 E v S) :
    SuppIn S (muB E v S) ∧ E.uLow (muB E v S) ≤ v ∧ v ≤ E.uBar (muB E v S) := by
  have hex : ∃ μ, SuppIn S μ ∧ E.uLow μ ≤ v ∧ v ≤ E.uBar μ := by
    unfold Case1 at h1; unfold Case2 at h2
    push_neg at h1 h2
    obtain ⟨μ₁, hμ₁, hl⟩ := h1
    obtain ⟨μ₂, hμ₂, hu⟩ := h2
    obtain ⟨μ, hμ, hμl, hμu⟩ := Bridge.bridge E μ₁ μ₂ v hl hu
    refine ⟨μ, ⟨(convex_stdSimplex ℝ Θ).segment_subset hμ₁.1 hμ₂.1 hμ, ?_⟩, hμl, hμu⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hμ
    intro θ hθ
    by_contra hn
    apply hθ
    have e1 : μ₁ θ = 0 := by by_contra h; exact hn (hμ₁.2 θ h)
    have e2 : μ₂ θ = 0 := by by_contra h; exact hn (hμ₂.2 θ h)
    simp [e1, e2]
  unfold muB; rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem inf'_thStar (h : Hist Θ) (hne : (St h).Nonempty) :
    (St h).inf' hne E.uState = E.uState (thStar E h) := by
  obtain ⟨hm, hmin⟩ := thStar_spec E h hne
  exact le_antisymm (Finset.inf'_le _ hm) (Finset.le_inf' _ _ hmin)

theorem St_nonempty_of_recv {p : PMF ℕ} {h : Hist Θ} (hne : (recvInfo p h).Nonempty) :
    (St h).Nonempty := by
  obtain ⟨P, hP⟩ := hne
  refine ⟨P.θ, mem_St.2 fun x hx => hP.1.2.2.2.1 x ?_⟩
  rw [← hP.2] at hx
  exact mem_of_mem_disclosed hx

theorem thStar_revealed {h : Hist Θ} {θ : Θ} (hθ : St h = {θ}) : thStar E h = θ := by
  have hne : (St h).Nonempty := by rw [hθ]; simp
  have := (thStar_spec E h hne).1
  rw [hθ] at this; simpa using this

variable (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)

theorem alphaU_off {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {g : Hist Θ} (hg : g ≠ [])
    (μ : Hist Θ → Θ → ℝ) : alphaU E v0 σE lx μ (x' :: g) = tgt E (v0 x') (μ (x' :: g)) := by
  simp only [alphaU, if_neg hx, if_neg hg]

open Classical in
theorem Rt_off {x' : Experiment Θ × ℕ} {g : Hist Θ} (hg : g ≠ []) (hne : (St (x' :: g)).Nonempty) :
    Rt E v0 (x' :: g) = if Case1 E (v0 x') (St (x' :: g)) then E.uState (thStar E (x' :: g))
      else v0 x' := by
  have hlen : (x' :: g).length ≠ 1 := by
    have := List.length_pos_iff.2 hg; simp; omega
  unfold Rt
  rw [if_neg hlen, dif_pos hne, inf'_thStar]; rfl

theorem suppIn_single_of_mem {S : Finset Θ} {θ : Θ} (hθ : θ ∈ S) : SuppIn S (Pi.single θ 1) := by
  refine ⟨single_mem_simplex θ, fun θ' h => ?_⟩
  by_cases h' : θ' = θ
  · rw [h']; exact hθ
  · simp [h'] at h

theorem not_case1_and_case2 {v : ℝ} {S : Finset Θ} (hS : S.Nonempty) (h1 : Case1 E v S)
    (h2 : Case2 E v S) : False := by
  obtain ⟨θ, hθ⟩ := hS
  have a := h1 _ (suppIn_single_of_mem hθ)
  have b := h2 _ (suppIn_single_of_mem hθ)
  have c := Bridge.uLow_le_uBar E (Pi.single θ 1 : Θ → ℝ)
  linarith

/-- **Actual versus designed values.** At an off-path receiver set `x' :: g` (`g ≠ []`) with
beliefs supported on the consistent states, and the designated beliefs at non-revealing sets,
the receiver's reply gives the sender at most the designed value, with equality unless the set
is in case 2. -/
theorem R_off (hA1 : E.Assumption1) (μ : Hist Θ → Θ → ℝ) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE)
    {g : Hist Θ} (hg : g ≠ []) (hS : (St (x' :: g)).Nonempty)
    (hsupp : SuppIn (St (x' :: g)) (μ (x' :: g)))
    (hdes1 : ¬ Revealed (x' :: g) → Case1 E (v0 x') (St (x' :: g)) →
      μ (x' :: g) = Pi.single (thStar E (x' :: g)) 1)
    (hdes3 : ¬ Revealed (x' :: g) → ¬ Case1 E (v0 x') (St (x' :: g)) →
      ¬ Case2 E (v0 x') (St (x' :: g)) → μ (x' :: g) = muB E (v0 x') (St (x' :: g))) :
    recvValue E (alphaU E v0 σE lx μ) (x' :: g) ≤ Rt E v0 (x' :: g) ∧
      (¬ Case2 E (v0 x') (St (x' :: g)) →
        recvValue E (alphaU E v0 σE lx μ) (x' :: g) = Rt E v0 (x' :: g)) := by
  classical
  have hT := value_tgt E (alphaU E v0 σE lx μ) (x' :: g) (v0 x') (μ (x' :: g))
    (alphaU_off E v0 σE lx hx hg μ)
  rw [Rt_off E v0 hg hS]
  by_cases h1 : Case1 E (v0 x') (St (x' :: g))
  · rw [if_pos h1]
    have hμ : μ (x' :: g) = Pi.single (thStar E (x' :: g)) 1 := by
      by_cases hr : Revealed (x' :: g)
      · obtain ⟨θ, hθ⟩ := hr
        rw [thStar_revealed E hθ]
        exact simplex_single (hθ ▸ hsupp)
      · exact hdes1 hr h1
    have hlt := h1 _ hsupp
    have hv := hT.2.1 hlt
    rw [hv, hμ, uLow_single E hA1]
    exact ⟨le_rfl, fun _ => rfl⟩
  · rw [if_neg h1]
    by_cases h2 : Case2 E (v0 x') (St (x' :: g))
    · refine ⟨?_, fun h => absurd h2 h⟩
      have hlt := h2 _ hsupp
      rw [hT.2.2 hlt]
      linarith [Bridge.uLow_le_uBar E (μ (x' :: g))]
    · have hb : E.uLow (μ (x' :: g)) ≤ v0 x' ∧ v0 x' ≤ E.uBar (μ (x' :: g)) := by
        by_cases hr : Revealed (x' :: g)
        · obtain ⟨θ, hθ⟩ := hr
          have hμ := simplex_single (hθ ▸ hsupp)
          unfold Case1 at h1; unfold Case2 at h2
          push_neg at h1 h2
          obtain ⟨μ₁, hμ₁, hl⟩ := h1
          obtain ⟨μ₂, hμ₂, hu⟩ := h2
          have e1 : μ₁ = Pi.single θ 1 := simplex_single (hθ ▸ hμ₁)
          have e2 : μ₂ = Pi.single θ 1 := simplex_single (hθ ▸ hμ₂)
          rw [e1] at hl
          rw [e2] at hu
          rw [hμ]; exact ⟨hl, hu⟩
        · rw [hdes3 hr h1 h2]; exact (muB_spec E h1 h2).2
      have := hT.1 hb.1 hb.2
      exact ⟨this.le, fun _ => this⟩

/-- designed values are at most `max(u(θ), v0)` for every consistent state `θ` -/
theorem Rt_le_max {x' : Experiment Θ × ℕ} {g : Hist Θ} {θ : Θ} (hθ : θ ∈ St (x' :: g)) :
    Rt E v0 (x' :: g) ≤ max (E.uState θ) (v0 x') := by
  classical
  unfold Rt
  split_ifs with h1 h2 h3
  · exact le_max_right _ _
  · exact (Finset.inf'_le _ hθ).trans (le_max_left _ _)
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- a designed value above the threshold comes from case 1 -/
theorem case1_of_Rt_gt {x' : Experiment Θ × ℕ} {g : Hist Θ} (hg : g ≠ [])
    (hS : (St (x' :: g)).Nonempty) (h : v0 x' < Rt E v0 (x' :: g)) :
    Case1 E (v0 x') (St (x' :: g)) := by
  classical
  rw [Rt_off E v0 hg hS] at h
  by_contra hc
  rw [if_neg hc] at h
  exact lt_irrefl _ h

end Unb

end SelectiveDisclosure


/-! The designated classes: the first class of a non-revealing off-path set `x' :: g`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

/-! ### Comparisons of keys -/

theorem key_lt_disc {t t' : ℕ} {s s' : Sig Θ} (h : nDisc s < nDisc s') : key t s < key t' s' := by
  unfold key; rw [Prod.Lex.toLex_lt_toLex]; left; exact h

theorem key_lt_exh {t t' : ℕ} {s s' : Sig Θ} (h1 : nDisc s = nDisc s') (h : exh t s < exh t' s') :
    key t s < key t' s' := by
  unfold key; rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h1, ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]; left; exact h

theorem key_lt_stop {t t' : ℕ} {s s' : Sig Θ} (h1 : nDisc s = nDisc s') (h2 : exh t s = exh t' s')
    (h : nStop s < nStop s') : key t s < key t' s' := by
  unfold key; rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h1, ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h2, ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]; left; exact h

/-! ### Lists -/

theorem disclosed_desig (a y : Experiment Θ × ℕ) (b : Hist Θ) :
    disclosed (a :: (b ++ [y])) (Finset.Icc 1 b.length) = a :: b := by
  simp only [disclosed, List.cons.injEq, true_and, List.zipIdx_append, List.filter_append]
  have h1 : (b.zipIdx 1).filter (fun z => decide (z.2 ∈ Finset.Icc 1 b.length)) = b.zipIdx 1 := by
    rw [List.filter_eq_self]
    intro z hz
    have := List.le_snd_of_mem_zipIdx hz
    have := List.snd_lt_add_of_mem_zipIdx hz
    simp only [Finset.mem_Icc, decide_eq_true_eq]; omega
  rw [h1]
  simp [List.zipIdx_map_fst]

theorem singleton_of_sub_code {S : Finset Θ} {s : ℕ} (hS : S.Nonempty)
    (h : S ⊆ {θ | code θ = s}.toFinset) : ∃ θ, S = {θ} := by
  obtain ⟨θ, hθ⟩ := hS
  refine ⟨θ, Finset.eq_singleton_iff_unique_mem.2 ⟨hθ, fun θ' hθ' => ?_⟩⟩
  have a := h hθ; have b := h hθ'
  simp only [Set.mem_toFinset, Set.mem_setOf_eq] at a b
  exact code_inj (b.trans a.symm)

theorem revealed_of_revE {h : Hist Θ} {s : ℕ} (hS : (St (h ++ [(revE, s)])).Nonempty) :
    Revealed (h ++ [(revE, s)]) :=
  singleton_of_sub_code hS (St_append_revE h s)

theorem revealed_of_sub {h h' : Hist Θ} (hsub : ∀ x ∈ h, x ∈ h') (hS : (St h').Nonempty)
    (hr : Revealed h) : Revealed h' := by
  obtain ⟨θ, hθ⟩ := hr
  have hsub' : St h' ⊆ {θ} := hθ ▸ St_mono hsub
  obtain ⟨θ', hθ'⟩ := hS
  have : θ' = θ := by simpa using hsub' hθ'
  subst this
  exact ⟨θ', Finset.eq_singleton_iff_unique_mem.2 ⟨hθ', fun x hx => by simpa using hsub' hx⟩⟩

/-! ### Prescribed disclosures reaching a non-revealing off-path set -/

theorem argD_cases (hs : Hist Θ) :
    argD E v0 hs = ∅ ∨ vOf v0 hs < Rt E v0 (disclosed hs (argD E v0 hs)) := by
  unfold argD
  split_ifs with h
  · left; rfl
  · right
    push_neg at h
    obtain ⟨D, hD, hlt⟩ := h
    have spec := Classical.choose_spec ((Finset.Icc 1 (hs.length - 1)).powerset.exists_max_image
      (fun D => Rt E v0 (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)
    exact hlt.trans_le (spec.2 D hD)

theorem disclosed_all' (hs : Hist Θ) (D : Finset ℕ) (hD : Finset.Icc 1 (hs.length - 1) ⊆ D) :
    disclosed hs D = hs := by
  cases hs with
  | nil => rfl
  | cons y rest =>
    simp only [disclosed, List.cons.injEq, true_and]
    have : (rest.zipIdx 1).filter (fun z => decide (z.2 ∈ D)) = rest.zipIdx 1 := by
      rw [List.filter_eq_self]
      intro z hz
      have h1 := List.le_snd_of_mem_zipIdx hz
      have h2 := List.snd_lt_add_of_mem_zipIdx hz
      simp only [decide_eq_true_eq]
      apply hD
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc]
      omega
    rw [this, List.zipIdx_map_fst]

theorem disclosed_empty (y : Experiment Θ × ℕ) (r : Hist Θ) : disclosed (y :: r) ∅ = [y] := by
  simp [disclosed]

theorem disc_classify {t : ℕ} {hs : Hist Θ} {D : Finset ℕ} {x' : Experiment Θ × ℕ} {g : Hist Θ}
    (hx : x'.1 ≠ σE) (hg : g ≠ []) (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
    (hdisc : (sigU E v0 σE cc).disclose t hs D ≠ 0) (hd : disclosed hs D = x' :: g) :
    (hs = x' :: (g ++ [(zexp E v0 (x' :: g), 1)]) ∧ D = Finset.Icc 1 g.length) ∨
      (Case1 E (v0 x') (St (x' :: g)) ∧ ¬ Revealed hs ∧ OffHead σE hs) := by
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => simp [disclosed] at hd
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : y = x' := by simp only [disclosed, List.cons.injEq] at hd; exact hd.1
  subst hy
  have hne1 : ∀ z, [z] ≠ y :: g := fun z h => by
    simp only [List.cons.injEq] at h; exact hg h.2.symm
  simp only [sigU, discU] at hdisc
  split_ifs at hdisc with hdes hm hr hlt ho
  · left
    obtain rfl := pure_ne hdisc
    have spec := Classical.choose_spec (Classical.choose_spec hdes)
    revert spec hd
    generalize Classical.choose (Classical.choose_spec hdes) = b
    generalize Classical.choose hdes = a
    rintro hd ⟨hx2, -⟩
    rw [hx2, disclosed_desig] at hd
    simp only [List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨hx2, rfl⟩
  · exfalso
    have spec := Classical.choose_spec (Classical.choose_spec hm)
    revert spec hdisc
    generalize Classical.choose (Classical.choose_spec hm) = b
    generalize Classical.choose hm = a
    rintro hdisc ⟨hx2, -⟩
    rcases mixD_support hdisc with rfl | rfl
    · rw [disclosed_empty] at hd; exact hne1 _ hd
    · rw [hx2, disclosed_two', if_pos (Finset.mem_singleton_self 1)] at hd
      apply hnr
      rw [← hd] at hS ⊢
      exact revealed_of_revE (h := [a]) hS
  · exfalso
    obtain rfl := pure_ne hdisc
    rw [disclosed_all' _ _ subset_rfl] at hd
    rw [← hd] at hnr
    exact hnr hr.2
  · exfalso
    obtain rfl := pure_ne hdisc
    rw [disclosed_empty] at hd; exact hne1 _ hd
  · right
    obtain rfl := pure_ne hdisc
    rcases argD_cases E v0 (y :: r) with h0 | hlt'
    · rw [h0, disclosed_empty] at hd; exact absurd hd (hne1 _)
    · rw [hd] at hlt'
      exact ⟨case1_of_Rt_gt E v0 hg hS hlt', fun h => hr ⟨ho, h⟩, ho⟩
  · exfalso
    exact ho (offHead_cons σE hx r)

theorem St_nonempty_of_feas {p : PMF ℕ} {P : Play Θ} (hF : Feasible p P) : (St P.hs).Nonempty :=
  ⟨P.θ, mem_St.2 hF.2.2.2.1⟩

theorem nextU_off_nr {h : Hist Θ} (ho : OffHead σE h) (hnr : ¬ Revealed h) :
    nextU σE h = PMF.pure (some revE) := by
  unfold nextU; rw [if_pos ⟨ho, hnr⟩]

theorem offHead_of_prefix {h h' : Hist Θ} (ho : OffHead σE h') (hne : h ≠ []) (hp : h <+: h') :
    OffHead σE h := by
  obtain ⟨x', r, rfl, hx⟩ := ho
  obtain ⟨y, r', rfl⟩ : ∃ y r', h = y :: r' := by
    cases h with
    | nil => exact absurd rfl hne
    | cons y r' => exact ⟨y, r', rfl⟩
  obtain ⟨zs, hz⟩ := hp
  simp only [List.cons_append, List.cons.injEq] at hz
  rw [hz.1]; exact offHead_cons σE hx r'

/-- a non-revealing off-path full history of length `≥ 2` carries a stopping deviation or an
experimenting deviation at the last slot -/
theorem stop_or_exh {p : PMF ℕ} {P : Play Θ} (hF : Feasible p P) (ho : OffHead σE P.hs)
    (hnr : ¬ Revealed P.hs) (h2 : 2 ≤ P.hs.length) :
    (P.hs.length, SAct.stop) ∈ devs (sigU E v0 σE cc) P ∨
      (1 ≤ P.t ∧ ∃ σ, (P.t, SAct.exp σ) ∈ devs (sigU E v0 σE cc) P) := by
  set G := sigU E v0 σE cc
  have hS := St_nonempty_of_feas hF
  by_cases hl : P.hs.length ≤ P.t
  · left
    have : stopDevs G P.t P.hs = [(P.hs.length, SAct.stop)] := by
      unfold stopDevs
      rw [if_pos ⟨hl, by
        show nextU σE P.hs none = 0
        rw [nextU_off_nr σE ho hnr]; simp [PMF.pure_apply]⟩]
    rw [devs, this]; simp
  · right
    have hlen : P.hs.length = P.t + 1 := by have := hF.2.2.1; omega
    have hne : P.hs ≠ [] := hF.2.1
    obtain ⟨pre, y, hpy⟩ : ∃ pre y, P.hs = pre ++ [y] :=
      ⟨P.hs.dropLast, P.hs.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hpl : pre.length = P.t := by
      have := congrArg List.length hpy; simp at this; omega
    have hpne : pre ≠ [] := by
      intro h0; rw [h0] at hpl; simp at hpl; omega
    have hpo : OffHead σE pre := offHead_of_prefix σE ho hpne ⟨[y], hpy.symm⟩
    have hsub : ∀ x ∈ pre, x ∈ P.hs := fun x hx => by rw [hpy]; simp [hx]
    have hpnr : ¬ Revealed pre := fun hr => hnr (revealed_of_sub hsub hS hr)
    have hy : y.1 ≠ revE := by
      intro hy
      apply hnr
      have : P.hs = pre ++ [(revE, y.2)] := by rw [hpy, ← hy]
      rw [this] at hS ⊢
      exact revealed_of_revE hS
    refine ⟨by omega, y.1, ?_⟩
    have hz : G.next P.t pre (some y.1) = 0 := by
      show nextU σE pre (some y.1) = 0
      rw [nextU_off_nr σE hpo hpnr]; simpa [PMF.pure_apply] using hy
    rw [devs, hpy, prefDevs_append G P.t pre [y] hpne]
    simp only [expDevs, hz, if_true, hpl]
    simp

/-! ### Shapes of signature entries -/

theorem expDevs_exp (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), ∀ e ∈ expDevs G t pre ys, ∃ σ, e.2 = SAct.exp σ := by
  intro ys
  induction ys with
  | nil => intro pre e he; simp [expDevs] at he
  | cons y ys ih =>
    intro pre e he
    simp only [expDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨_, rfl⟩
      · simp at he
    · exact ih _ e he

theorem prefDevs_exp (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) :
    ∀ e ∈ prefDevs G t h, ∃ σ, e.2 = SAct.exp σ := by
  intro e he
  cases h with
  | nil => simp [prefDevs] at he
  | cons x0 r =>
    simp only [prefDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨_, rfl⟩
      · simp at he
    · exact expDevs_exp G t r [x0] e he

theorem nDisc_prefDevs (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) : nDisc (prefDevs G t h) = 0 := by
  unfold nDisc
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨σ, hσ⟩ := prefDevs_exp G t h e he
  obtain ⟨i, a⟩ := e
  simp only at hσ; subst hσ; simp [isDisc]

theorem nStop_prefDevs (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) : nStop (prefDevs G t h) = 0 := by
  unfold nStop
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨σ, hσ⟩ := prefDevs_exp G t h e he
  obtain ⟨i, a⟩ := e
  simp only at hσ; subst hσ; simp [isStop]

theorem nDisc_stopDevs (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) : nDisc (stopDevs G t h) = 0 := by
  unfold stopDevs; split_ifs <;> simp [nDisc, isDisc]

theorem nDisc_devsQ_of (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (h : G.disclose t hs D ≠ 0) : nDisc (devsQ G t hs D) = 0 := by
  unfold devsQ discDevs
  rw [if_neg h, List.append_nil, nDisc_append, nDisc_prefDevs, nDisc_stopDevs]

theorem discDevs_nil_of_nDisc {G : SenderStrategy Θ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ}
    (h : nDisc (devsQ G t hs D) = 0) : G.disclose t hs D ≠ 0 := by
  intro h0
  unfold devsQ discDevs at h
  rw [if_pos h0, nDisc_append] at h
  simp [nDisc, isDisc] at h

/-- `sigU` does not depend on the type in its experimenting and disclosure choices -/
theorem expDevs_t (t t' : ℕ) :
    ∀ (ys pre : Hist Θ), expDevs (sigU E v0 σE cc) t pre ys = expDevs (sigU E v0 σE cc) t' pre ys := by
  intro ys
  induction ys with
  | nil => intro pre; rfl
  | cons y ys ih => intro pre; simp only [expDevs, ih]; rfl

theorem prefDevs_t (t t' : ℕ) (h : Hist Θ) :
    prefDevs (sigU E v0 σE cc) t h = prefDevs (sigU E v0 σE cc) t' h := by
  cases h with
  | nil => rfl
  | cons x r => simp only [prefDevs, expDevs_t E v0 σE cc t t']

theorem devsQ_t {t t' : ℕ} {hs : Hist Θ} (D : Finset ℕ) (ht : hs.length ≤ t) (ht' : hs.length ≤ t') :
    devsQ (sigU E v0 σE cc) t hs D = devsQ (sigU E v0 σE cc) t' hs D := by
  simp only [devsQ, prefDevs_t E v0 σE cc t t', stopDevs, ht, ht', true_and, discDevs]
  rfl

/-! ### The designated history -/

/-- the designated full history of the off-path set `x' :: g` -/
noncomputable def Hd (x' : Experiment Θ × ℕ) (g : Hist Θ) : Hist Θ :=
  x' :: (g ++ [(zexp E v0 (x' :: g), 1)])

theorem Hd_length (x' : Experiment Θ × ℕ) (g : Hist Θ) : (Hd E v0 x' g).length = g.length + 2 := by
  simp [Hd]

theorem zexp_ne_revE (h : Hist Θ) : zexp E v0 h ≠ revE := by
  classical
  intro heq
  obtain ⟨θ, -⟩ := E.prior.support_nonempty
  have h1 : revE θ (code θ) = 1 := by simp [revE, PMF.pure_apply]
  rw [← heq] at h1
  have h3 := three_le_code θ
  unfold zexp at h1
  split_ifs at h1
  · simp only [PMF.pure_apply] at h1
    split_ifs at h1 with h4 h5 <;> first | omega | exact zero_ne_one h1
  · rw [bern_other (by omega) (by omega)] at h1; exact zero_ne_one h1

theorem discU_desig {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
    (hnr : ¬ Revealed (x' :: g)) (hc2 : ¬ Case2 E (v0 x') (St (x' :: g))) :
    discU E v0 σE cc (Hd E v0 x' g) = PMF.pure (Finset.Icc 1 g.length) := by
  have hd : ∃ a b, Desig E v0 σE (Hd E v0 x' g) a b := ⟨x', g, rfl, hg, hx, hnr, hc2⟩
  unfold discU
  rw [dif_pos hd]
  have spec := (Classical.choose_spec (Classical.choose_spec hd)).1
  revert spec
  generalize Classical.choose (Classical.choose_spec hd) = b
  generalize Classical.choose hd = a
  intro spec
  unfold Hd at spec
  simp only [List.cons.injEq] at spec
  have := List.append_inj_left' spec.2 (by simp)
  rw [this]

theorem Hd_revealed {x' : Experiment Θ × ℕ} {g : Hist Θ} (hS : (St (x' :: g)).Nonempty)
    (h1 : Case1 E (v0 x') (St (x' :: g))) : St (Hd E v0 x' g) = {thStar E (x' :: g)} := by
  classical
  obtain ⟨hm, -⟩ := thStar_spec E (x' :: g) hS
  have hz : zexp E v0 (x' :: g) = fun θ => PMF.pure (if θ = thStar E (x' :: g) then 1 else 2) := by
    unfold zexp; rw [if_pos (show Case1 E (vOf v0 (x' :: g)) (St (x' :: g)) from h1)]
  ext θ
  simp only [Finset.mem_singleton]
  constructor
  · intro hθ
    rw [mem_St] at hθ
    have := hθ (zexp E v0 (x' :: g), 1) (by simp [Hd])
    rw [hz] at this
    by_contra hne
    simp [hne, PMF.pure_apply] at this
  · rintro rfl
    rw [mem_St] at hm ⊢
    intro y hy
    simp only [Hd, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl | hy | rfl
    · exact hm _ (by simp)
    · exact hm _ (by simp [hy])
    · rw [hz]; simp [PMF.pure_apply]

section Desig

variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
  (hc2 : ¬ Case2 E (v0 x') (St (x' :: g)))
include hx hg hnr hS hc2

theorem desig_disc_ne (t : ℕ) :
    (sigU E v0 σE cc).disclose t (Hd E v0 x' g) (Finset.Icc 1 g.length) ≠ 0 := by
  show discU E v0 σE cc _ _ ≠ 0
  rw [discU_desig E v0 σE cc hx hg hnr hc2]; simp [PMF.pure_apply]

theorem desig_nDisc (t : ℕ) :
    nDisc (devsQ (sigU E v0 σE cc) t (Hd E v0 x' g) (Finset.Icc 1 g.length)) = 0 :=
  nDisc_devsQ_of _ _ _ _ (desig_disc_ne E v0 σE cc hx hg hnr hS hc2 t)

theorem desig_mem_z (t : ℕ) :
    (g.length + 1, SAct.exp (zexp E v0 (x' :: g))) ∈
      devsQ (sigU E v0 σE cc) t (Hd E v0 x' g) (Finset.Icc 1 g.length) := by
  have hz : (sigU E v0 σE cc).next t (x' :: g) (some (zexp E v0 (x' :: g))) = 0 := by
    show nextU σE (x' :: g) _ = 0
    rw [nextU_off_nr σE (offHead_cons σE hx g) hnr]
    simpa [PMF.pure_apply] using zexp_ne_revE E v0 (x' :: g)
  have : Hd E v0 x' g = (x' :: g) ++ [(zexp E v0 (x' :: g), 1)] := by simp [Hd]
  rw [devsQ, this, prefDevs_append _ t _ _ (by simp)]
  simp only [expDevs, hz, if_true, List.length_cons]
  simp

theorem desig_exh (t : ℕ) (ht : g.length + 2 ≤ t) :
    exh t (devsQ (sigU E v0 σE cc) t (Hd E v0 x' g) (Finset.Icc 1 g.length)) = 0 := by
  unfold exh
  rw [if_neg]
  rintro ⟨-, σ, hσ⟩
  simp only [devsQ, List.mem_append] at hσ
  rcases hσ with (hσ | hσ) | hσ
  · have := prefDevs_pos _ t _ _ hσ
    rw [Hd_length] at this; simp at this; omega
  · unfold stopDevs at hσ; split_ifs at hσ <;> simp at hσ
  · unfold discDevs at hσ
    rw [if_neg (desig_disc_ne E v0 σE cc hx hg hnr hS hc2 t)] at hσ; simp at hσ

theorem desig_exh_low :
    exh (g.length + 1)
      (devsQ (sigU E v0 σE cc) (g.length + 1) (Hd E v0 x' g) (Finset.Icc 1 g.length)) = 1 := by
  unfold exh
  rw [if_pos ⟨by omega, _, desig_mem_z E v0 σE cc hx hg hnr hS hc2 _⟩]

theorem desig_nStop (h1 : Case1 E (v0 x') (St (x' :: g))) (t : ℕ) :
    nStop (devsQ (sigU E v0 σE cc) t (Hd E v0 x' g) (Finset.Icc 1 g.length)) = 0 := by
  have hst : stopDevs (sigU E v0 σE cc) t (Hd E v0 x' g) = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨-, h0⟩
    have : nextU σE (Hd E v0 x' g) = PMF.pure none :=
      nextU_rev σE ⟨_, Hd_revealed E v0 hS h1⟩
    change nextU σE (Hd E v0 x' g) none = 0 at h0
    rw [this] at h0; simp [PMF.pure_apply] at h0
  have hdd : discDevs (sigU E v0 σE cc) t (Hd E v0 x' g) (Finset.Icc 1 g.length) = [] := by
    unfold discDevs; rw [if_neg (desig_disc_ne E v0 σE cc hx hg hnr hS hc2 t)]
  rw [devsQ, hst, hdd, List.append_nil, List.append_nil, nStop_prefDevs]

end Desig

theorem key_exh_eq {t t' : ℕ} {s s' : Sig Θ} (h : key t s = key t' s') : exh t s = exh t' s' := by
  have := congrArg (fun x => (ofLex (ofLex x).2).1) h
  simpa [key] using this

theorem key_eq_of_exh {t t' : ℕ} {s : Sig Θ} (h : exh t s = exh t' s) : key t s = key t' s := by
  unfold key; rw [h]

theorem nStop_pos_of_mem {s : Sig Θ} {i : ℕ} (h : (i, SAct.stop) ∈ s) : 0 < nStop s := by
  unfold nStop
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨h, rfl⟩)

theorem exh_eq_one {t : ℕ} {s : Sig Θ} (ht : 1 ≤ t) {σ : Experiment Θ} (h : (t, SAct.exp σ) ∈ s) :
    exh t s = 1 := by
  unfold exh; rw [if_pos ⟨ht, σ, h⟩]

theorem hs_length_ge {x' : Experiment Θ × ℕ} {g : Hist Θ} (hg : g ≠ []) {p : PMF ℕ} {P : Play Θ}
    (hP : P ∈ recvInfo p (x' :: g)) : 2 ≤ P.hs.length := by
  have h1 := length_disclosed P.hs P.D
  rw [hP.2] at h1
  have h2 := List.length_pos_iff.2 hg
  simp only [List.length_cons] at h1
  omega

section Desig2

variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
  (hc2 : ¬ Case2 E (v0 x') (St (x' :: g)))
include hx hg hnr hS hc2

/-- the key of the designated class -/
noncomputable def kd (x' : Experiment Θ × ℕ) (g : Hist Θ) : RK :=
  key (g.length + 2) (devsQ (sigU E v0 σE cc) (g.length + 2) (Hd E v0 x' g) (Finset.Icc 1 g.length))

theorem key_desig {t : ℕ} (ht : g.length + 2 ≤ t) :
    key t (devsQ (sigU E v0 σE cc) t (Hd E v0 x' g) (Finset.Icc 1 g.length)) =
      kd E v0 σE cc x' g := by
  unfold kd
  rw [devsQ_t E v0 σE cc _ (by rw [Hd_length]; omega) (show (Hd E v0 x' g).length ≤ g.length + 2 by
    rw [Hd_length])]
  rw [devsQ_t E v0 σE cc _ (show (Hd E v0 x' g).length ≤ g.length + 2 by rw [Hd_length])
    (show (Hd E v0 x' g).length ≤ t by rw [Hd_length]; omega)]
  apply key_eq_of_exh
  rw [← devsQ_t E v0 σE cc _ (show (Hd E v0 x' g).length ≤ g.length + 2 by rw [Hd_length])
    (show (Hd E v0 x' g).length ≤ t by rw [Hd_length]; omega)]
  rw [desig_exh E v0 σE cc hx hg hnr hS hc2 _ le_rfl]
  rw [devsQ_t E v0 σE cc _ (show (Hd E v0 x' g).length ≤ g.length + 2 by rw [Hd_length])
    (show (Hd E v0 x' g).length ≤ t by rw [Hd_length]; omega)]
  rw [desig_exh E v0 σE cc hx hg hnr hS hc2 _ ht]

/-- **Minimality.** The designated class is the first class meeting `x' :: g`. -/
theorem kd_le {p : PMF ℕ} {P : Play Θ} (hP : P ∈ recvInfo p (x' :: g)) :
    kd E v0 σE cc x' g ≤ key P.t (devs (sigU E v0 σE cc) P) := by
  set G := sigU E v0 σE cc
  have hd0 := desig_nDisc E v0 σE cc hx hg hnr hS hc2 (g.length + 2)
  have hex0 := desig_exh E v0 σE cc hx hg hnr hS hc2 (g.length + 2) le_rfl
  rw [devs_eq]
  by_cases hn : nDisc (devsQ G P.t P.hs P.D) = 0
  · have hdisc := discDevs_nil_of_nDisc hn
    rcases disc_classify E v0 σE cc hx hg hnr hS hdisc hP.2 with ⟨hH, hD⟩ | ⟨h1, hnrP, hoP⟩
    · have hH' : P.hs = Hd E v0 x' g := hH
      rw [hH', hD]
      have hlen := hP.1.2.2.1
      rw [hH', Hd_length] at hlen
      by_cases ht : g.length + 2 ≤ P.t
      · exact (key_desig E v0 σE cc hx hg hnr hS hc2 ht).ge
      · have ht' : P.t = g.length + 1 := by omega
        rw [ht']
        refine (key_lt_exh ?_ ?_).le
        · rw [hd0, desig_nDisc E v0 σE cc hx hg hnr hS hc2]
        · rw [hex0, desig_exh_low E v0 σE cc hx hg hnr hS hc2]; omega
    · have hns := desig_nStop E v0 σE cc hx hg hnr hS hc2 h1 (g.length + 2)
      rcases stop_or_exh E v0 σE cc hP.1 hoP hnrP (hs_length_ge hg hP)
        with hst | ⟨ht1, σ, hσ⟩
      · rw [devs_eq] at hst
        by_cases he : exh P.t (devsQ G P.t P.hs P.D) = 0
        · exact (key_lt_stop (by rw [hd0, hn]) (by rw [hex0, he])
            (by rw [hns]; exact nStop_pos_of_mem hst)).le
        · exact (key_lt_exh (by rw [hd0, hn]) (by rw [hex0]; omega)).le
      · rw [devs_eq] at hσ
        exact (key_lt_exh (by rw [hd0, hn]) (by rw [hex0, exh_eq_one ht1 hσ]; omega)).le
  · exact (key_lt_disc (by rw [hd0]; omega)).le

/-- **The designated class.** A play of `x' :: g` in the designated class runs the designated
history, discloses `{1, …, |g|}`, and has type `≥ |g| + 2`. -/
theorem desig_class {p : PMF ℕ} {P : Play Θ} (hP : P ∈ recvInfo p (x' :: g))
    (hk : key P.t (devs (sigU E v0 σE cc) P) = kd E v0 σE cc x' g) :
    P.hs = Hd E v0 x' g ∧ P.D = Finset.Icc 1 g.length ∧ g.length + 2 ≤ P.t := by
  have hs_eq := (rank Θ).inj _ _ _ _ hk
  have hexP := key_exh_eq hk
  have hex0 := desig_exh E v0 σE cc hx hg hnr hS hc2 (g.length + 2) le_rfl
  rw [hex0] at hexP
  have hn : nDisc (devsQ (sigU E v0 σE cc) P.t P.hs P.D) = 0 := by
    rw [← devs_eq, hs_eq]; exact desig_nDisc E v0 σE cc hx hg hnr hS hc2 _
  have hdisc := discDevs_nil_of_nDisc hn
  rcases disc_classify E v0 σE cc hx hg hnr hS hdisc hP.2 with ⟨hH, hD⟩ | ⟨h1, hnrP, hoP⟩
  · have hH' : P.hs = Hd E v0 x' g := hH
    refine ⟨hH', hD, ?_⟩
    have hlen := hP.1.2.2.1
    rw [hH', Hd_length] at hlen
    by_contra ht
    have ht' : P.t = g.length + 1 := by omega
    have := desig_exh_low E v0 σE cc hx hg hnr hS hc2
    rw [devs_eq, hH', hD, ht'] at hexP
    omega
  · exfalso
    have hns := desig_nStop E v0 σE cc hx hg hnr hS hc2 h1 (g.length + 2)
    rcases stop_or_exh E v0 σE cc hP.1 hoP hnrP (hs_length_ge hg hP)
      with hst | ⟨ht1, σ, hσ⟩
    · rw [hs_eq] at hst
      have := nStop_pos_of_mem hst
      omega
    · have := exh_eq_one ht1 hσ
      omega

end Desig2

end Unb

end SelectiveDisclosure


/-! Beliefs at the designated sets. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

theorem stratStep_le_one (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stratStep G t pre ys ≤ 1 := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stratStep]
  | cons y ys ih =>
    intro pre
    simp only [stratStep]
    exact mul_le_one' (PMF.coe_le_one _ _) (ih _)

theorem stratF_le_one (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    stratF G t hs D ≤ 1 := by
  unfold stratF
  refine mul_le_one' (mul_le_one' ?_ ?_) (PMF.coe_le_one _ _)
  · cases hs with
    | nil => simp [stratPath]
    | cons x r => exact mul_le_one' (PMF.coe_le_one _ _) (stratStep_le_one G t r _)
  · split_ifs
    · exact PMF.coe_le_one _ _
    · exact le_rfl

theorem Fd_le_one (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Fd G t hs D ≤ 1 :=
  stratF_le_one _ _ _ _

theorem Fd_ne_zero (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (P : Play Θ)
    (hP : Feasible p P) : Fd G P.t P.hs P.D ≠ 0 := by
  have h := playLaw_forced_ne_zero E p G P hP
  rw [playLaw_factor E p _ P hP] at h
  intro h0
  apply h
  rw [show stratF (forced G (devs G P)) P.t P.hs P.D = Fd G P.t P.hs P.D from rfl, h0, mul_zero]

section Desig3

variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
  (hc2 : ¬ Case2 E (v0 x') (St (x' :: g)))
include hx hg hnr hS hc2

/-- the state-free total weight of the designated class -/
noncomputable def cD (p : PMF ℕ) (x' : Experiment Θ × ℕ) (g : Hist Θ) : ENNReal :=
  ∑' t, if g.length + 2 ≤ t then p t * Fd (sigU E v0 σE cc) t (Hd E v0 x' g)
    (Finset.Icc 1 g.length) else 0

theorem S_desig (p : PMF ℕ) (θ : Θ) :
    (genLex E p (sigU E v0 σE cc) (rank Θ)).S
      (recvInfo p (x' :: g) ∩ {P | P.θ = θ} ∩ (genLex E p (sigU E v0 σE cc) (rank Θ)).cls
        (kd E v0 σE cc x' g)) =
      E.prior θ * (lik θ (Hd E v0 x' g) * cD E v0 σE cc p x' g) := by
  set G := sigU E v0 σE cc
  rw [show kd E v0 σE cc x' g = (rank Θ).κ' (g.length + 2)
    (devsQ G (g.length + 2) (Hd E v0 x' g) (Finset.Icc 1 g.length)) from rfl]
  rw [genLex_S_theta E p _ (rank Θ) (recvInfo p (x' :: g))
    {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = x' :: g} θ _ ?hX]
  case hX =>
    intro q hpos
    constructor
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
  congr 1
  set Z := {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = x' :: g} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        (rank Θ).κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = (rank Θ).κ' (g.length + 2)
          (devsQ G (g.length + 2) (Hd E v0 x' g) (Finset.Icc 1 g.length))} with hZ
  have hcls : ∀ q ∈ Z, (∀ y ∈ q.2.1, y.1 θ y.2 ≠ 0) →
      q.2.1 = Hd E v0 x' g ∧ q.2.2 = Finset.Icc 1 g.length ∧ g.length + 2 ≤ q.1 := by
    intro q hq hpos
    have hmem : (⟨θ, q.1, q.2.1, q.2.2⟩ : Play Θ) ∈ recvInfo p (x' :: g) :=
      ⟨⟨hq.2.1.1, hq.2.1.2.1, hq.2.1.2.2.1, hpos, hq.2.1.2.2.2⟩, hq.1.2⟩
    exact desig_class E v0 σE cc hx hg hnr hS hc2 hmem hq.2.2
  let i : ℕ → ℕ × Hist Θ × Finset ℕ := fun t => (t, Hd E v0 x' g, Finset.Icc 1 g.length)
  have hinj : Function.Injective i := fun a b h => by simpa [i] using congrArg Prod.fst h
  have hsupp : Function.support (fun q => Z.indicator
      (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q) ⊆ Set.range i := by
    intro q hq
    have hq' : q ∈ Z := by
      by_contra hn; exact hq (Set.indicator_of_notMem hn _)
    have hlik : lik θ q.2.1 ≠ 0 := by
      intro h0; apply hq; simp only [Set.indicator_of_mem hq', h0, mul_zero, zero_mul]
    have hpos : ∀ y ∈ q.2.1, y.1 θ y.2 ≠ 0 := by
      by_contra hn; exact hlik (lik_eq_zero hn)
    obtain ⟨h1, h2, -⟩ := hcls q hq' hpos
    exact ⟨q.1, by simp only [i]; ext <;> simp [h1, h2]⟩
  rw [← Function.Injective.tsum_eq hinj hsupp, cD, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  simp only [i]
  by_cases ht : g.length + 2 ≤ t
  · rw [if_pos ht]
    by_cases hp : p t = 0
    · rw [hp]; simp only [zero_mul, mul_zero]
      exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
    · have hF : Feas0 p t (Hd E v0 x' g) (Finset.Icc 1 g.length) := ⟨hp, by simp [Hd],
        by rw [Hd_length]; omega, by rw [Hd_length]; intro i hi; simp at hi ⊢; omega⟩
      rw [Set.indicator_of_mem (show (t, Hd E v0 x' g, Finset.Icc 1 g.length) ∈ Z from
        ⟨⟨hF, disclosed_desig _ _ _⟩, hF, key_desig E v0 σE cc hx hg hnr hS hc2 ht⟩)]
      ring
  · rw [if_neg ht, mul_zero]
    by_cases hq : (t, Hd E v0 x' g, Finset.Icc 1 g.length) ∈ Z
    · rw [Set.indicator_of_mem hq]
      by_cases hpos : ∀ y ∈ Hd E v0 x' g, y.1 θ y.2 ≠ 0
      · exact absurd (hcls _ hq hpos).2.2 ht
      · simp [lik_eq_zero hpos]
    · exact Set.indicator_of_notMem hq _

/-- **Belief at a designated set.** With unbounded type support, the receiver's belief at a
non-revealing, non-case-2 off-path set is the naive belief from the designated history. -/
theorem recvBelief_desig (p : PMF ℕ) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
    (hθ0 : (St (Hd E v0 x' g)).Nonempty) (θ : Θ) :
    recvBelief (genLex E p (sigU E v0 σE cc) (rank Θ)).nu p (x' :: g) θ =
      naiveBelief E (Hd E v0 x' g) θ := by
  obtain ⟨t0, ht0, hp0⟩ := hunb (g.length + 2)
  obtain ⟨θ0, hθ0⟩ := hθ0
  set P0 : Play Θ := ⟨θ0, t0, Hd E v0 x' g, Finset.Icc 1 g.length⟩
  have hF0 : Feasible p P0 := ⟨hp0, by simp [P0, Hd], by simp only [P0]; rw [Hd_length]; omega,
    mem_St.1 hθ0, by simp only [P0]; rw [Hd_length]; intro i hi; simp at hi ⊢; omega⟩
  have hR0 : P0 ∈ recvInfo p (x' :: g) := ⟨hF0, disclosed_desig _ _ _⟩
  refine (genLex E p (sigU E v0 σE cc) (rank Θ)).recvBelief_naive E (x' :: g)
    (kd E v0 σE cc x' g) ⟨P0, hR0, key_desig E v0 σE cc hx hg hnr hS hc2 ht0⟩
    (fun P hP => kd_le E v0 σE cc hx hg hnr hS hc2 hP) (Hd E v0 x' g) (cD E v0 σE cc p x' g)
    ?_ ?_ (S_desig E v0 σE cc hx hg hnr hS hc2 p) θ
  · intro h0
    rw [cD, ENNReal.tsum_eq_zero] at h0
    have := h0 t0
    rw [if_pos ht0] at this
    exact mul_ne_zero hp0 (Fd_ne_zero E p _ P0 hF0) this
  · refine ne_top_of_le_ne_top (b := ∑' t, p t) (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top) ?_
    refine ENNReal.tsum_le_tsum fun t => ?_
    split_ifs
    · exact mul_le_of_le_one_right' (Fd_le_one _ _ _ _)
    · exact zero_le

end Desig3
theorem naiveLik_snoc (h : Hist Θ) (y : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E (h ++ [y]) θ = naiveLik E h θ * (y.1 θ y.2).toReal := by
  simp [naiveLik, List.map_append, List.prod_append, mul_assoc]

theorem Hd_eq (x' : Experiment Θ × ℕ) (g : Hist Θ) :
    Hd E v0 x' g = (x' :: g) ++ [(zexp E v0 (x' :: g), 1)] := by simp [Hd]

theorem naiveBelief_Hd_case1 {x' : Experiment Θ × ℕ} {g : Hist Θ} (hS : (St (x' :: g)).Nonempty)
    (h1 : Case1 E (v0 x') (St (x' :: g))) :
    naiveBelief E (Hd E v0 x' g) = Pi.single (thStar E (x' :: g)) 1 := by
  classical
  set θs := thStar E (x' :: g)
  have hz : zexp E v0 (x' :: g) = fun θ => PMF.pure (if θ = θs then 1 else 2) := by
    unfold zexp; rw [if_pos (show Case1 E (vOf v0 (x' :: g)) (St (x' :: g)) from h1)]
  have hL : ∀ θ, naiveLik E (Hd E v0 x' g) θ = if θ = θs then naiveLik E (x' :: g) θs else 0 := by
    intro θ
    rw [Hd_eq, naiveLik_snoc, hz]
    by_cases h : θ = θs
    · subst h; simp [PMF.pure_apply]
    · simp [h, PMF.pure_apply]
  have hpos : 0 < naiveLik E (x' :: g) θs :=
    naiveLik_pos E _ _ (mem_St.1 (thStar_spec E _ hS).1)
  funext θ
  unfold naiveBelief
  simp only [hL, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : θ = θs
  · subst h; simp [div_self hpos.ne']
  · simp [h]

theorem Lmin_spec {h : Hist Θ} (hS : (St h).Nonempty) :
    0 < Lmin E h ∧ ∀ θ ∈ St h, Lmin E h ≤ naiveLik E h θ := by
  unfold Lmin
  rw [dif_pos hS]
  refine ⟨(Finset.lt_inf'_iff _).2 fun θ hθ => naiveLik_pos E h θ (mem_St.1 hθ),
    fun θ hθ => Finset.inf'_le _ hθ⟩

theorem naiveBelief_Hd_case3 {x' : Experiment Θ × ℕ} {g : Hist Θ} (hS : (St (x' :: g)).Nonempty)
    (h1 : ¬ Case1 E (v0 x') (St (x' :: g))) (h2 : ¬ Case2 E (v0 x') (St (x' :: g))) :
    naiveBelief E (Hd E v0 x' g) = muB E (v0 x') (St (x' :: g)) := by
  classical
  set μ := muB E (v0 x') (St (x' :: g))
  obtain ⟨⟨⟨hμ0, hμ1⟩, hμS⟩, -⟩ := muB_spec E h1 h2
  obtain ⟨hL0, hLle⟩ := Lmin_spec E hS
  set L := Lmin E (x' :: g)
  have hz : zexp E v0 (x' :: g) = fun θ => bern (if θ ∈ St (x' :: g) then
      μ θ * L / naiveLik E (x' :: g) θ else 0) := by
    unfold zexp; rw [if_neg (show ¬ Case1 E (vOf v0 (x' :: g)) (St (x' :: g)) from h1)]; rfl
  have hμle : ∀ θ, μ θ ≤ 1 := fun θ => by
    rw [← hμ1]; exact Finset.single_le_sum (fun i _ => hμ0 i) (Finset.mem_univ θ)
  have hL : ∀ θ, naiveLik E (Hd E v0 x' g) θ = μ θ * L := by
    intro θ
    rw [Hd_eq, naiveLik_snoc, hz]
    by_cases hθ : θ ∈ St (x' :: g)
    · have hn := naiveLik_pos E _ θ (mem_St.1 hθ)
      have r0 : 0 ≤ μ θ * L / naiveLik E (x' :: g) θ :=
        div_nonneg (mul_nonneg (hμ0 θ) hL0.le) hn.le
      have r1 : μ θ * L / naiveLik E (x' :: g) θ ≤ 1 := by
        rw [div_le_one hn]
        calc μ θ * L ≤ 1 * naiveLik E (x' :: g) θ :=
              mul_le_mul (hμle θ) (hLle θ hθ) hL0.le zero_le_one
          _ = _ := one_mul _
      simp only [if_pos hθ]
      rw [bern_one r0 r1, ENNReal.toReal_ofReal r0]
      field_simp
    · have hμθ : μ θ = 0 := by by_contra hc; exact hθ (hμS θ hc)
      have hn : naiveLik E (x' :: g) θ = 0 := by
        unfold naiveLik
        rw [mem_St] at hθ; push_neg at hθ
        obtain ⟨y, hy, h0⟩ := hθ
        rw [List.prod_eq_zero, mul_zero]
        exact List.mem_map.2 ⟨y, hy, by simp [h0]⟩
      simp [hn, hμθ]
  funext θ
  unfold naiveBelief
  simp only [hL]
  rw [← Finset.sum_mul, hμ1, one_mul, mul_div_assoc, div_self hL0.ne', mul_one]

end Unb

end SelectiveDisclosure


/-! Pointwise bounds on the sender's continuation values. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem bdd_const {X : Type*} (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩

theorem expect_le_of_support {X : Type*} (q : PMF X) {f : X → ℝ} (hf : Bdd f) {c : ℝ}
    (h : ∀ x, q x ≠ 0 → f x ≤ c) : expect q f ≤ c := by
  have := expect_mono q hf (bdd_const c) h
  rwa [expect_const] at this

theorem le_expect_of_support {X : Type*} (q : PMF X) {f : X → ℝ} (hf : Bdd f) {c : ℝ}
    (h : ∀ x, q x ≠ 0 → c ≤ f x) : c ≤ expect q f := by
  have := expect_mono q (bdd_const c) hf h
  rwa [expect_const] at this

/-- the receiver sets reachable from the sender's experimenting node `(θ, t, h)` -/
theorem contExp_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) {h' : Hist Θ}
    (hh : σs.contExp θ t h h' ≠ 0) :
    ∃ hs D, h <+: hs ∧ hs.length ≤ h.length + (t + 1 - h.length) ∧
      ((∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ x ∈ hs, x.1 θ x.2 ≠ 0) ∧
      σs.addRun θ t (t + 1 - h.length) h hs ≠ 0 ∧ σs.disclose t hs D ≠ 0 ∧
      h' = disclosed hs D := by
  unfold SenderStrategy.contExp SenderStrategy.contDisc at hh
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hh
  obtain ⟨hs, hhs, hmem⟩ := hh
  rw [PMF.support_map] at hmem
  obtain ⟨D, hD, rfl⟩ := hmem
  rw [PMF.mem_support_iff] at hhs hD
  obtain ⟨h1, h2, h3⟩ := addRun_support σs θ t _ h hs hhs
  exact ⟨hs, D, h1, h2, h3, hhs, hD, rfl⟩

/-- **Pointwise continuation bound.** If, in state `θ`, every receiver set the sender can reach
from the experimenting node `(t, h)` (by disclosing a subset of a full history extending `h`
with at most `t + 1` pairs, all of positive probability in `θ`) gives the sender at most `c`,
then the expected continuation payoff of any sender strategy is at most `c`. -/
theorem expect_contExp_le (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ)
    (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0)
    (c : ℝ) (hb : ∀ hs D, h <+: hs → hs.length ≤ t + 1 → (∀ x ∈ hs, x.1 θ x.2 ≠ 0) →
      recvValue E α (disclosed hs D) ≤ c) :
    expect (σs.contExp θ t h) (recvValue E α) ≤ c := by
  refine expect_le_of_support _ (bdd_recvValue E α) fun h' hh => ?_
  obtain ⟨hs, D, h1, h2, h3, -, -, rfl⟩ := contExp_support σs θ t h hh
  exact hb hs D h1 (by omega) (h3 hpos)

/-- the continuation-value form of the pointwise bound -/
theorem contValueExp_le_of_pointwise (E : Environment Θ A) (α : ReceiverStrategy Θ A)
    (σs : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ)
    (hb0 : ∀ θ, 0 ≤ b θ) (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0) (c : Θ → ℝ)
    (hc : ∀ θ, b θ ≠ 0 → ∀ hs D, h <+: hs → hs.length ≤ t + 1 → (∀ x ∈ hs, x.1 θ x.2 ≠ 0) →
      recvValue E α (disclosed hs D) ≤ c θ) :
    contValueExp E σs α t h b ≤ ∑ θ, b θ * c θ := by
  unfold contValueExp
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hθ : b θ = 0
  · simp [hθ]
  · exact mul_le_mul_of_nonneg_left
      (expect_contExp_le E α σs θ t h hlen (hpos θ hθ) (c θ) (hc θ hθ)) (hb0 θ)

/-- the disclosure-node form -/
theorem contValueDisc_le_of_pointwise (E : Environment Θ A) (α : ReceiverStrategy Θ A)
    (σs : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (b : Θ → ℝ) (hb0 : ∀ θ, 0 ≤ b θ) (c : ℝ)
    (hc : ∀ D, recvValue E α (disclosed hs D) ≤ c) :
    contValueDisc E σs α t hs b ≤ (∑ θ, b θ) * c := by
  unfold contValueDisc
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hb0 θ)
  refine expect_le_of_support _ (bdd_recvValue E α) fun h' hh => ?_
  unfold SenderStrategy.contDisc at hh
  rw [← PMF.mem_support_iff, PMF.support_map] at hh
  obtain ⟨D, -, rfl⟩ := hh
  exact hc D

end Infra

end SelectiveDisclosure


/-! Receiver beliefs of any CPS are probability vectors supported on the states consistent with
the disclosed history. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem recvInfo_sub (p : PMF ℕ) (h : Hist Θ) : recvInfo p h ⊆ feasibleSet p :=
  fun _ hP => hP.1

theorem recvBelief_zero_of (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) (θ : Θ) (x : Experiment Θ × ℕ) (hx : x ∈ h)
    (h0 : x.1 θ x.2 = 0) : recvBelief ν p h θ = 0 := by
  unfold recvBelief
  rw [cps_inter hν (recvInfo_sub p h) hne]
  have : {P : Play Θ | P.θ = θ} ∩ recvInfo p h = ∅ := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hθ hP
    have hxs : x ∈ P.hs := by
      have := hP.2
      rw [← this] at hx
      exact mem_of_mem_disclosed hx
    exact hP.1.2.2.2.1 x hxs (hθ ▸ h0)
  rw [this, hν.empty _ (recvInfo_sub p h) hne, ENNReal.toReal_zero]

theorem recvBelief_sum (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) : ∑ θ, recvBelief ν p h θ = 1 := by
  unfold recvBelief
  have hB := recvInfo_sub p h
  have hfin : ∀ θ ∈ (Finset.univ : Finset Θ), ν (recvInfo p h) {P | P.θ = θ} ≠ ⊤ :=
    fun θ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hne _)
  rw [← ENNReal.toReal_sum hfin]
  have hU : (Set.univ : Set (Play Θ)) = ⋃ θ ∈ (Finset.univ : Finset Θ), {P | P.θ = θ} := by
    ext P; simp
  have hsum : ν (recvInfo p h) (⋃ θ ∈ (Finset.univ : Finset Θ), {P : Play Θ | P.θ = θ}) =
      ∑ θ, ν (recvInfo p h) {P | P.θ = θ} := by
    rw [← cpsM_apply hν hB hne]
    rw [measure_biUnion_finset]
    · simp only [cpsM_apply hν hB hne]
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun P ha hb => hab (ha.symm.trans hb)
    · intro θ _; exact mset _
  rw [← hsum, ← hU, hν.univ _ hB hne, ENNReal.toReal_one]

/-- The receiver's belief at a reached information set is a probability vector on the states that
give every disclosed pair positive probability. -/
theorem recvBelief_simplex_support (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) :
    recvBelief ν p h ∈ stdSimplex ℝ Θ ∧
      ∀ θ, recvBelief ν p h θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0 :=
  ⟨⟨fun θ => ENNReal.toReal_nonneg, recvBelief_sum p ν hν h hne⟩,
    fun θ hθ x hx h0 => hθ (recvBelief_zero_of p ν hν h hne θ x hx h0)⟩

end Infra

end SelectiveDisclosure


/-! The assembled assessment for unbounded type support: receiver values. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

/-- the threshold at the off-path head set `[x']`: the value of the receiver's mixed reply -/
noncomputable def v0L : Experiment Θ × ℕ → ℝ := fun x' => ∑ a, (lx x' a).toReal * E.us a

/-- the sender strategy -/
noncomputable abbrev GU : SenderStrategy Θ := sigU E (v0L E lx) σE cc

/-- the CPS -/
noncomputable abbrev νU : ConditionalLaw (Play Θ) := (genLex E p (GU E σE lx cc) (rank Θ)).nu

/-- the receiver strategy -/
noncomputable abbrev αU : ReceiverStrategy Θ A :=
  alphaU E (v0L E lx) σE lx (recvBelief (νU E p σE lx cc) p)

theorem νU_cps : IsCPS p (νU E p σE lx cc) := (genLex E p (GU E σE lx cc) (rank Θ)).isCPS

theorem suppIn_recv {h : Hist Θ} (hne : (recvInfo p h).Nonempty) :
    SuppIn (St h) (recvBelief (νU E p σE lx cc) p h) := by
  obtain ⟨h1, h2⟩ := Infra.recvBelief_simplex_support p _ (νU_cps E p σE lx cc) h hne
  exact ⟨h1, fun θ hθ => mem_St.2 (h2 θ hθ)⟩

theorem R_head {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) :
    recvValue E (αU E p σE lx cc) [x'] = v0L E lx x' := by
  unfold recvValue v0L
  simp only [alphaU, if_neg hx, if_true]

theorem St_Hd_nonempty {x' : Experiment Θ × ℕ} {g : Hist Θ} (hS : (St (x' :: g)).Nonempty)
    (v0 : Experiment Θ × ℕ → ℝ) (h2 : ¬ Case2 E (v0 x') (St (x' :: g))) :
    (St (Hd E v0 x' g)).Nonempty := by
  classical
  by_cases h1 : Case1 E (v0 x') (St (x' :: g))
  · rw [Hd_revealed E v0 hS h1]; simp
  · obtain ⟨⟨⟨hμ0, hμ1⟩, hμS⟩, -⟩ := muB_spec E h1 h2
    obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Finset.univ, muB E (v0 x') (St (x' :: g)) θ ≠ 0 := by
      by_contra hc; push_neg at hc
      rw [Finset.sum_eq_zero (fun θ _ => hc θ (Finset.mem_univ θ))] at hμ1; exact zero_ne_one hμ1
    have hθS := hμS θ hθ
    obtain ⟨hL0, hLle⟩ := Lmin_spec E hS
    have hn := naiveLik_pos E _ θ (mem_St.1 hθS)
    have hpos : 0 < muB E (v0 x') (St (x' :: g)) θ * Lmin E (x' :: g) / naiveLik E (x' :: g) θ :=
      div_pos (mul_pos (lt_of_le_of_ne (hμ0 θ) (Ne.symm hθ)) hL0) hn
    have hμle : muB E (v0 x') (St (x' :: g)) θ ≤ 1 := by
      rw [← hμ1]; exact Finset.single_le_sum (fun i _ => hμ0 i) (Finset.mem_univ θ)
    have r1 : muB E (v0 x') (St (x' :: g)) θ * Lmin E (x' :: g) / naiveLik E (x' :: g) θ ≤ 1 := by
      rw [div_le_one hn]
      calc _ ≤ 1 * naiveLik E (x' :: g) θ := mul_le_mul hμle (hLle θ hθS) hL0.le zero_le_one
        _ = _ := one_mul _
    refine ⟨θ, mem_St.2 fun y hy => ?_⟩
    rw [Hd_eq] at hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact mem_St.1 hθS y hy
    · show zexp E v0 (x' :: g) θ 1 ≠ 0
      unfold zexp
      rw [if_neg (show ¬ Case1 E (vOf v0 (x' :: g)) (St (x' :: g)) from h1)]
      simp only [if_pos hθS]
      rw [show vOf v0 (x' :: g) = v0 x' from rfl, bern_one hpos.le r1]
      simpa using hpos

/-- **Values at off-path sets.** With unbounded type support, at every reachable off-path set
`x' :: g` the receiver's reply gives the sender at most the designed value, with equality unless
the set is in case 2. -/
theorem R_off_U (hA1 : E.Assumption1) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
    {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {g : Hist Θ} (hg : g ≠ [])
    (hne : (recvInfo p (x' :: g)).Nonempty) :
    recvValue E (αU E p σE lx cc) (x' :: g) ≤ Rt E (v0L E lx) (x' :: g) ∧
      (¬ Case2 E (v0L E lx x') (St (x' :: g)) →
        recvValue E (αU E p σE lx cc) (x' :: g) = Rt E (v0L E lx) (x' :: g)) := by
  have hS := St_nonempty_of_recv hne
  refine R_off E (v0L E lx) σE lx hA1 _ hx hg hS (suppIn_recv E p σE lx cc hne) ?_ ?_
  · intro hnr h1
    have h2 : ¬ Case2 E (v0L E lx x') (St (x' :: g)) := fun h2 =>
      not_case1_and_case2 E hS h1 h2
    funext θ
    rw [recvBelief_desig E (v0L E lx) σE cc hx hg hnr hS h2 p hunb
      (St_Hd_nonempty E hS _ h2) θ, naiveBelief_Hd_case1 E (v0L E lx) hS h1]
  · intro hnr h1 h2
    funext θ
    rw [recvBelief_desig E (v0L E lx) σE cc hx hg hnr hS h2 p hunb
      (St_Hd_nonempty E hS _ h2) θ, naiveBelief_Hd_case3 E (v0L E lx) hS h1 h2]

end Unb

end SelectiveDisclosure


/-! Disclosure optimality of the constructed sender strategy (off-path heads). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

theorem disclosed_inter (hs : Hist Θ) (D : Finset ℕ) :
    disclosed hs D = disclosed hs (D ∩ Finset.Icc 1 (hs.length - 1)) := by
  cases hs with
  | nil => rfl
  | cons y r =>
    simp only [disclosed, List.cons.injEq, true_and]
    congr 1
    apply List.filter_congr
    intro z hz
    have h1 := List.le_snd_of_mem_zipIdx hz
    have h2 := List.snd_lt_add_of_mem_zipIdx hz
    simp only [Finset.mem_inter, Finset.mem_Icc, List.length_cons, Nat.add_sub_cancel,
      decide_eq_decide]
    constructor
    · intro h; exact ⟨h, by omega, by omega⟩
    · intro h; exact h.1

theorem St_disclosed (hs : Hist Θ) (D : Finset ℕ) : St hs ⊆ St (disclosed hs D) :=
  St_mono fun x hx => mem_of_mem_disclosed hx

theorem recv_nonempty_of {t : ℕ} {hs : Hist Θ} (hpt : p t ≠ 0) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St hs) (D : Finset ℕ) :
    (recvInfo p (disclosed hs D)).Nonempty := by
  refine ⟨⟨θ, t, hs, D ∩ Finset.Icc 1 (hs.length - 1)⟩,
    ⟨hpt, hne, hlen, mem_St.1 hθ, Finset.inter_subset_right⟩, (disclosed_inter hs D).symm⟩

theorem disclosed_cons (y : Experiment Θ × ℕ) (r : Hist Θ) (D : Finset ℕ) :
    ∃ g, disclosed (y :: r) D = y :: g := ⟨_, rfl⟩

/-- actual values are at most the designed values at every reachable off-path set -/
theorem R_le_Rt (hA1 : E.Assumption1) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
    {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (g : Hist Θ) (hne : (recvInfo p (x' :: g)).Nonempty) :
    recvValue E (αU E p σE lx cc) (x' :: g) ≤ Rt E (v0L E lx) (x' :: g) := by
  rcases eq_or_ne g [] with rfl | hg
  · rw [R_head E p σE lx cc hx]; simp [Rt, vOf]
  · exact (R_off_U E p σE lx cc hA1 hunb hx hg hne).1

/-- at a revealed off-path set the sender gets the full-information payoff -/
theorem R_revealed (hA1 : E.Assumption1) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {g : Hist Θ}
    (hg : g ≠ []) (hne : (recvInfo p (x' :: g)).Nonempty) {θ : Θ} (hθ : St (x' :: g) = {θ}) :
    recvValue E (αU E p σE lx cc) (x' :: g) = E.uState θ := by
  have hμ := simplex_single (hθ ▸ suppIn_recv E p σE lx cc hne)
  have hT := value_tgt E (αU E p σE lx cc) (x' :: g) (v0L E lx x')
    (recvBelief (νU E p σE lx cc) p (x' :: g)) (alphaU_off E _ σE lx hx hg _)
  rw [hμ] at hT
  have hu := uLow_single E hA1 θ
  have hb : E.uBar (Pi.single θ 1) = E.uState θ := rfl
  rcases lt_trichotomy (v0L E lx x') (E.uState θ) with h | h | h
  · rw [hT.2.1 (by rw [hu]; exact h), hu]
  · rw [hT.1 (by rw [hu, h]) (by rw [hb, h]), h]
  · rw [hT.2.2 (by rw [hb]; exact h), hu]
section Off

variable (hA1 : E.Assumption1) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
include hA1 hunb

/-- every reachable off-path set gives at most `max(u(θ), v0)` in a consistent state `θ` -/
theorem R_le_max {t : ℕ} {x' : Experiment Θ × ℕ} {r : Hist Θ} (hx : x'.1 ≠ σE) (hpt : p t ≠ 0)
    (hlen : (x' :: r).length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St (x' :: r)) (D : Finset ℕ) :
    recvValue E (αU E p σE lx cc) (disclosed (x' :: r) D) ≤ max (E.uState θ) (v0L E lx x') := by
  obtain ⟨g, hg⟩ := disclosed_cons x' r D
  have hne := recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθ D
  rw [hg] at hne ⊢
  have hθ' : θ ∈ St (x' :: g) := hg ▸ St_disclosed _ D hθ
  exact (R_le_Rt E p σE lx cc hA1 hunb hx g hne).trans (Rt_le_max E _ hθ')

end Off
theorem muB_supp_Hd {x' : Experiment Θ × ℕ} {g : Hist Θ} (v0 : Experiment Θ × ℕ → ℝ)
    (hS : (St (x' :: g)).Nonempty) (h1 : ¬ Case1 E (v0 x') (St (x' :: g)))
    (h2 : ¬ Case2 E (v0 x') (St (x' :: g))) {θ : Θ}
    (hθ : muB E (v0 x') (St (x' :: g)) θ ≠ 0) : θ ∈ St (Hd E v0 x' g) := by
  classical
  obtain ⟨⟨⟨hμ0, hμ1⟩, hμS⟩, -⟩ := muB_spec E h1 h2
  have hθS := hμS θ hθ
  obtain ⟨hL0, hLle⟩ := Lmin_spec E hS
  have hn := naiveLik_pos E _ θ (mem_St.1 hθS)
  have hpos : 0 < muB E (v0 x') (St (x' :: g)) θ * Lmin E (x' :: g) / naiveLik E (x' :: g) θ :=
    div_pos (mul_pos (lt_of_le_of_ne (hμ0 θ) (Ne.symm hθ)) hL0) hn
  have hμle : muB E (v0 x') (St (x' :: g)) θ ≤ 1 := by
    rw [← hμ1]; exact Finset.single_le_sum (fun i _ => hμ0 i) (Finset.mem_univ θ)
  have r1 : muB E (v0 x') (St (x' :: g)) θ * Lmin E (x' :: g) / naiveLik E (x' :: g) θ ≤ 1 := by
    rw [div_le_one hn]
    calc _ ≤ 1 * naiveLik E (x' :: g) θ := mul_le_mul hμle (hLle θ hθS) hL0.le zero_le_one
      _ = _ := one_mul _
  refine mem_St.2 fun y hy => ?_
  rw [Hd_eq] at hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact mem_St.1 hθS y hy
  · show zexp E v0 (x' :: g) θ 1 ≠ 0
    unfold zexp
    rw [if_neg (show ¬ Case1 E (vOf v0 (x' :: g)) (St (x' :: g)) from h1)]
    simp only [if_pos hθS]
    rw [show vOf v0 (x' :: g) = v0 x' from rfl, bern_one hpos.le r1]
    simpa using hpos

theorem mixD_one {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : mixD c {1} = ENNReal.ofReal (1 - c) := by
  unfold mixD
  rw [PMF.map_apply]
  rw [tsum_eq_single 2]
  · simp [bern_two h0 h1]
  · intro o ho
    by_cases h1' : o = 1
    · subst h1'; simp
    · simp only [h1', if_false, if_true]
      rw [bern_other h1' ho]

theorem code_of_mem_St {h : Hist Θ} {s : ℕ} {θ : Θ} (hθ : θ ∈ St (h ++ [(revE, s)])) : code θ = s := by
  have := St_append_revE h s hθ
  simpa using this

section Off2

variable (hA1 : E.Assumption1) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
  (hc : ∀ x' θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
  (hfp1 : ∀ x' θ, x'.1 ≠ σE → E.uState θ < v0L E lx x' → cc x' θ = 1)
  (hfp0 : ∀ x' θ, x'.1 ≠ σE → v0L E lx x' < E.uState θ → cc x' θ = 0)
  (hv0rev : ∀ x' θ, x'.1 ≠ σE → St [x'] = {θ} → v0L E lx x' = E.uState θ)
include hA1 hunb hc hfp1 hfp0 hv0rev

/-- **Disclosure values at revealed histories.** -/
theorem dval_revealed {t : ℕ} {x' : Experiment Θ × ℕ} {r : Hist Θ} (hx : x'.1 ≠ σE) (hpt : p t ≠ 0)
    (hlen : (x' :: r).length ≤ t + 1) {θ : Θ} (hθ : St (x' :: r) = {θ}) {D : Finset ℕ}
    (hD : (GU E σE lx cc).disclose t (x' :: r) D ≠ 0) :
    recvValue E (αU E p σE lx cc) (disclosed (x' :: r) D) = max (E.uState θ) (v0L E lx x') := by
  classical
  have hθm : θ ∈ St (x' :: r) := by rw [hθ]; simp
  have hrecv := fun D => recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθm D
  set v0 := v0L E lx with hv0def
  simp only [GU, sigU, discU] at hD
  split_ifs at hD with hdes hm hr hlt ho
  · obtain rfl := pure_ne hD
    have spec := Classical.choose_spec (Classical.choose_spec hdes)
    have hrecvD := hrecv (Finset.Icc 1 (Classical.choose (Classical.choose_spec hdes)).length)
    revert spec hrecvD
    generalize Classical.choose (Classical.choose_spec hdes) = b
    generalize Classical.choose hdes = a
    rintro ⟨hx2, hb, hxa, hnr, hc2⟩ hrecvD
    have hHd : x' :: r = Hd E v0 a b := hx2
    rw [hHd, Hd, disclosed_desig] at hrecvD ⊢
    have hS := St_nonempty_of_recv hrecvD
    rw [(R_off_U E p σE lx cc hA1 hunb hxa hb hrecvD).2 hc2, Rt_off E v0 hb hS]
    have hax : a = x' := by simp only [Hd, List.cons.injEq] at hHd; exact hHd.1.symm
    subst hax
    by_cases h1 : Case1 E (v0 a) (St (a :: b))
    · rw [if_pos h1]
      have hrev := Hd_revealed E v0 hS h1
      rw [← hHd, hθ] at hrev
      have hθs : θ = thStar E (a :: b) := by simpa using hrev
      rw [← hθs]
      have := h1 _ (suppIn_single_of_mem (show θ ∈ St (a :: b) from by
        rw [hθs]; exact (thStar_spec E _ hS).1))
      rw [uLow_single E hA1] at this
      exact (max_eq_left this.le).symm
    · rw [if_neg h1]
      obtain ⟨hμS, hl, -⟩ := muB_spec E h1 hc2
      have hsub : ∀ θ', muB E (v0 a) (St (a :: b)) θ' ≠ 0 → θ' ∈ ({θ} : Finset Θ) := by
        intro θ' h'
        rw [← hθ, hHd]; exact muB_supp_Hd E v0 hS h1 hc2 h'
      have hμ := simplex_single ⟨hμS.1, hsub⟩
      rw [hμ, uLow_single E hA1] at hl
      exact (max_eq_right hl).symm
  · have spec := Classical.choose_spec (Classical.choose_spec hm)
    revert spec hD
    generalize Classical.choose (Classical.choose_spec hm) = s
    generalize Classical.choose hm = a
    rintro hD ⟨hx2, hxa⟩
    have hax : a = x' := by simp only [List.cons.injEq] at hx2; exact hx2.1.symm
    subst hax
    have hcode : code θ = s := by
      rw [hx2] at hθm
      exact code_of_mem_St (h := [a]) hθm
    rw [← hcode, decode_code] at hD
    rcases mixD_support hD with rfl | rfl
    · rw [mixD_empty (hc _ _).1 (hc _ _).2] at hD
      have hcpos : 0 < cc a θ := by simpa using hD
      rw [disclosed_empty, R_head E p σE lx cc hxa]
      refine (max_eq_right ?_).symm
      by_contra hlt'
      push_neg at hlt'
      rw [hfp0 a θ hxa hlt'] at hcpos; exact lt_irrefl _ hcpos
    · rw [mixD_one (hc _ _).1 (hc _ _).2] at hD
      have hclt : cc a θ < 1 := by simpa using hD
      rw [hx2, disclosed_two', if_pos (Finset.mem_singleton_self 1)]
      have hne := hrecv {1}
      rw [hx2, disclosed_two', if_pos (Finset.mem_singleton_self 1)] at hne
      rw [R_revealed E p σE lx cc hA1 hxa (List.cons_ne_nil _ _) hne (by rw [← hx2]; exact hθ)]
      refine (max_eq_left ?_).symm
      by_contra hlt'
      push_neg at hlt'
      rw [hfp1 a θ hxa hlt'] at hclt; exact lt_irrefl _ hclt
  · obtain rfl := pure_ne hD
    rw [disclosed_all' _ _ subset_rfl]
    rw [thStar_revealed E hθ] at hlt
    rcases eq_or_ne r [] with rfl | hr0
    · have h := hv0rev x' θ hx hθ
      rw [show vOf v0 [x'] = v0 x' from rfl, h] at hlt
      exact absurd hlt (lt_irrefl _)
    · rw [R_revealed E p σE lx cc hA1 hx hr0 (by
        have := hrecv (Finset.Icc 1 ((x' :: r).length - 1))
        rwa [disclosed_all' _ _ subset_rfl] at this) hθ]
      exact (max_eq_left hlt.le).symm
  · obtain rfl := pure_ne hD
    rw [thStar_revealed E hθ] at hlt
    rw [disclosed_empty, R_head E p σE lx cc hx]
    exact (max_eq_right (not_lt.1 hlt)).symm
  · exact absurd ⟨ho, ⟨θ, hθ⟩⟩ hr
  · exact absurd (offHead_cons σE hx r) ho

end Off2
theorem argD_max (v0 : Experiment Θ × ℕ → ℝ) (y : Experiment Θ × ℕ) (r : Hist Θ) :
    ∀ D ∈ (Finset.Icc 1 ((y :: r).length - 1)).powerset,
      Rt E v0 (disclosed (y :: r) D) ≤ Rt E v0 (disclosed (y :: r) (argD E v0 (y :: r))) := by
  intro D hD
  unfold argD
  split_ifs with h
  · rw [disclosed_empty]
    simp only [Rt, List.length_singleton, if_true]
    exact h D hD
  · exact (Classical.choose_spec ((Finset.Icc 1 ((y :: r).length - 1)).powerset.exists_max_image
      (fun D => Rt E v0 (disclosed (y :: r) D)) ⟨∅, Finset.empty_mem_powerset _⟩)).2 D hD

theorem Rt_head (v0 : Experiment Θ × ℕ → ℝ) (y : Experiment Θ × ℕ) : Rt E v0 [y] = v0 y := by
  simp [Rt, vOf]

section Off3

variable (hA1 : E.Assumption1) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
include hA1 hunb

/-- **Disclosure optimality at non-revealing off-path histories.** -/
theorem dopt_nonrev {t : ℕ} {x' : Experiment Θ × ℕ} {r : Hist Θ} (hx : x'.1 ≠ σE) (hpt : p t ≠ 0)
    (hlen : (x' :: r).length ≤ t + 1) (hnr : ¬ Revealed (x' :: r)) {θ : Θ}
    (hθ : θ ∈ St (x' :: r)) {D : Finset ℕ} (hD : (GU E σE lx cc).disclose t (x' :: r) D ≠ 0)
    (D' : Finset ℕ) :
    recvValue E (αU E p σE lx cc) (disclosed (x' :: r) D') ≤
      recvValue E (αU E p σE lx cc) (disclosed (x' :: r) D) := by
  classical
  have hrecv := fun D => recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθ D
  have hSne : (St (x' :: r)).Nonempty := ⟨θ, hθ⟩
  set v0 := v0L E lx with hv0def
  have hR' : recvValue E (αU E p σE lx cc) (disclosed (x' :: r) D') ≤
      Rt E v0 (disclosed (x' :: r) D') := by
    obtain ⟨g, hg⟩ := disclosed_cons x' r D'
    have := hrecv D'
    rw [hg] at this ⊢
    exact R_le_Rt E p σE lx cc hA1 hunb hx g this
  simp only [GU, sigU, discU] at hD
  split_ifs at hD with hdes hm hr hlt ho
  · obtain rfl := pure_ne hD
    have spec := Classical.choose_spec (Classical.choose_spec hdes)
    have hrecvD := hrecv (Finset.Icc 1 (Classical.choose (Classical.choose_spec hdes)).length)
    revert spec hrecvD
    generalize Classical.choose (Classical.choose_spec hdes) = b
    generalize Classical.choose hdes = a
    rintro ⟨hx2, hb, hxa, hnrb, hc2⟩ hrecvD
    have hHd : x' :: r = Hd E v0 a b := hx2
    have hdis : disclosed (x' :: r) (Finset.Icc 1 b.length) = a :: b := by
      rw [hHd, Hd, disclosed_desig]
    rw [hdis] at hrecvD ⊢
    have hS := St_nonempty_of_recv hrecvD
    have h1 : ¬ Case1 E (v0 a) (St (a :: b)) := by
      intro h1
      apply hnr
      rw [hHd]; exact ⟨_, Hd_revealed E v0 hS h1⟩
    rw [(R_off_U E p σE lx cc hA1 hunb hxa hb hrecvD).2 hc2, Rt_off E v0 hb hS, if_neg h1]
    refine hR'.trans ?_
    obtain ⟨g', hg'⟩ := disclosed_cons x' r D'
    have hax : a = x' := by simp only [Hd, List.cons.injEq] at hHd; exact hHd.1.symm
    subst hax
    rw [hg']
    rcases eq_or_ne g' [] with rfl | hg0
    · rw [Rt_head]
    · have hS' : (St (a :: g')).Nonempty := ⟨θ, hg' ▸ St_disclosed _ D' hθ⟩
      rw [Rt_off E v0 hg0 hS']
      split_ifs with h1'
      · exfalso
        obtain ⟨hμS, hl, -⟩ := muB_spec E h1 hc2
        have hsub : SuppIn (St (a :: g')) (muB E (v0 a) (St (a :: b))) := by
          refine ⟨hμS.1, fun θ' h' => ?_⟩
          have := muB_supp_Hd E v0 hS h1 hc2 h'
          rw [← hHd] at this
          exact hg' ▸ St_disclosed _ D' this
        have := h1' _ hsub
        linarith
      · exact le_rfl
  · exfalso
    obtain ⟨hx2, -⟩ := Classical.choose_spec (Classical.choose_spec hm)
    apply hnr
    rw [hx2] at hSne ⊢
    exact revealed_of_revE (h := [Classical.choose hm]) hSne
  · exact absurd hr.2 hnr
  · exact absurd hr.2 hnr
  · obtain rfl := pure_ne hD
    have hmax := argD_max E v0 x' r (D' ∩ Finset.Icc 1 ((x' :: r).length - 1))
      (Finset.mem_powerset.2 Finset.inter_subset_right)
    rw [← disclosed_inter] at hmax
    refine hR'.trans (hmax.trans (le_of_eq ?_))
    rcases argD_cases E v0 (x' :: r) with h0 | hlt'
    · rw [h0, disclosed_empty, Rt_head, R_head E p σE lx cc hx]
    · obtain ⟨g, hg⟩ := disclosed_cons x' r (argD E v0 (x' :: r))
      have hne := hrecv (argD E v0 (x' :: r))
      rw [hg] at hlt' hne ⊢
      rcases eq_or_ne g [] with rfl | hg0
      · rw [Rt_head] at hlt'; exact absurd hlt' (lt_irrefl _)
      · have hS' := St_nonempty_of_recv hne
        have h1 := case1_of_Rt_gt E v0 hg0 hS' hlt'
        exact ((R_off_U E p σE lx cc hA1 hunb hx hg0 hne).2
          (fun h2 => not_case1_and_case2 E hS' h1 h2)).symm
  · exact absurd (offHead_cons σE hx r) ho

end Off3

end Unb

end SelectiveDisclosure


/-! The on-path (equilibrium-experiment) branch: values and disclosure optimality. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

theorem R_on_head {x : Experiment Θ × ℕ} (hx : x.1 = σE) (hne : (recvInfo p [x]).Nonempty) :
    recvValue E (αU E p σE lx cc) [x] = E.uBar (naiveBelief E [x]) := by
  have hα : αU E p σE lx cc [x] = PMF.pure (bestU E (recvBelief (νU E p σE lx cc) p [x])) := by
    simp only [αU, alphaU, if_pos hx, if_true]
  rw [recvValue_pure E _ _ _ hα, us_bestU]
  congr 1
  funext θ
  exact recvBelief_on E (v0L E lx) σE cc p hx hne θ

theorem naiveBelief_pos {x : Experiment Θ × ℕ} {θ : Θ} (hθ : θ ∈ St [x]) :
    0 < naiveBelief E [x] θ := by
  unfold naiveBelief
  have h1 := naiveLik_pos E [x] θ (mem_St.1 hθ)
  refine div_pos h1 (lt_of_lt_of_le h1 ?_)
  exact Finset.single_le_sum (fun θ' _ => naiveLik_nonneg E [x] θ') (Finset.mem_univ θ)

theorem R_on_le {x : Experiment Θ × ℕ} (hx : x.1 = σE) {g : Hist Θ} (hg : g ≠ [])
    (hne : (recvInfo p (x :: g)).Nonempty) (hSC : E.StronglyCredible (naiveBelief E [x])) :
    recvValue E (αU E p σE lx cc) (x :: g) ≤ E.uBar (naiveBelief E [x]) := by
  have hα : αU E p σE lx cc (x :: g) =
      PMF.pure (worstU E (recvBelief (νU E p σE lx cc) p (x :: g))) := by
    simp only [αU, alphaU, if_pos hx, if_neg hg]
  rw [recvValue_pure E _ _ _ hα, us_worstU]
  obtain ⟨hμ, hμS⟩ := suppIn_recv E p σE lx cc hne
  refine hSC _ hμ fun θ hθ => naiveBelief_pos E ?_
  exact St_mono (fun y hy => by simp at hy; simp [hy]) (hμS θ hθ.ne')

/-- **On-path disclosure optimality.** -/
theorem dopt_on (hSC : ∀ x : Experiment Θ × ℕ, x.1 = σE → (St [x]).Nonempty →
      E.StronglyCredible (naiveBelief E [x]))
    {t : ℕ} {x : Experiment Θ × ℕ} {r : Hist Θ} (hx : x.1 = σE) (hpt : p t ≠ 0)
    (hlen : (x :: r).length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St (x :: r)) (D' : Finset ℕ) :
    recvValue E (αU E p σE lx cc) (disclosed (x :: r) D') ≤ E.uBar (naiveBelief E [x]) := by
  have hrecv := fun D => recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθ D
  have hSx : (St [x]).Nonempty :=
    ⟨θ, St_mono (fun y hy => by simp at hy; simp [hy]) hθ⟩
  obtain ⟨g, hg⟩ := disclosed_cons x r D'
  have hne := hrecv D'
  rw [hg] at hne ⊢
  rcases eq_or_ne g [] with rfl | hg0
  · exact (R_on_head E p σE lx cc hx hne).le
  · exact R_on_le E p σE lx cc hx hg0 hne (hSC x hx hSx)

theorem disc_on {t : ℕ} {x : Experiment Θ × ℕ} (hx : x.1 = σE) (r : Hist Θ) {D : Finset ℕ}
    (hD : (GU E σE lx cc).disclose t (x :: r) D ≠ 0) : D = ∅ := by
  have : (GU E σE lx cc).disclose t (x :: r) = PMF.pure ∅ := discU_on E _ σE cc hx r
  rw [this] at hD; exact pure_ne hD

end Unb

end SelectiveDisclosure


/-! Optimality at disclosure information sets: disclosing only payoff-maximizing sets is optimal
under every belief. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem disc_optimal (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs σs' : SenderStrategy Θ)
    (t : ℕ) (hs : Hist Θ) (b : Θ → ℝ) (hb : ∀ θ, 0 ≤ b θ)
    (hopt : ∀ D, σs.disclose t hs D ≠ 0 → ∀ D',
      recvValue E α (disclosed hs D') ≤ recvValue E α (disclosed hs D)) :
    contValueDisc E σs' α t hs b ≤ contValueDisc E σs α t hs b := by
  obtain ⟨D0, hD0⟩ := (σs.disclose t hs).support_nonempty
  set V := recvValue E α (disclosed hs D0)
  have hσ : expect (σs.contDisc t hs) (recvValue E α) = V := by
    unfold SenderStrategy.contDisc
    rw [expect_map _ _ (bdd_recvValue E α)]
    rw [expect_congr _ (g := fun _ => V)]
    · exact expect_const _ _
    · intro D hD
      exact le_antisymm (hopt D0 hD0 D) (hopt D hD D0)
  have hσ' : expect (σs'.contDisc t hs) (recvValue E α) ≤ V := by
    unfold SenderStrategy.contDisc
    rw [expect_map _ _ (bdd_recvValue E α)]
    calc expect (σs'.disclose t hs) (recvValue E α ∘ disclosed hs)
        ≤ expect (σs'.disclose t hs) (fun _ => V) :=
          expect_mono _ (by obtain ⟨C, hC⟩ := bdd_recvValue E α; exact ⟨C, fun D => hC _⟩)
            ⟨|V|, fun _ => le_refl _⟩
            (fun D _ => hopt D0 hD0 D)
      _ = V := expect_const _ _
  unfold contValueDisc
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [hσ]
  exact mul_le_mul_of_nonneg_left hσ' (hb θ)

end Infra

end SelectiveDisclosure


/-! Sequential rationality of the constructed sender strategy. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

/-- the standing hypotheses of the construction -/
structure Hyp : Prop where
  hA1 : E.Assumption1
  hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0
  hc : ∀ x' θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1
  hfp1 : ∀ x' θ, x'.1 ≠ σE → E.uState θ < v0L E lx x' → cc x' θ = 1
  hfp0 : ∀ x' θ, x'.1 ≠ σE → v0L E lx x' < E.uState θ → cc x' θ = 0
  hv0rev : ∀ x' θ, x'.1 ≠ σE → St [x'] = {θ} → v0L E lx x' = E.uState θ
  hSC : ∀ x : Experiment Θ × ℕ, x.1 = σE → (St [x]).Nonempty →
      E.StronglyCredible (naiveBelief E [x])

variable {E p σE lx cc}

/-- **Disclosure optimality** at every feasible disclosure node. -/
theorem dopt_all (H : Hyp E p σE lx cc) {t : ℕ} {hs : Hist Θ} (hne : hs ≠ []) (hpt : p t ≠ 0)
    (hlen : hs.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St hs) {D : Finset ℕ}
    (hD : (GU E σE lx cc).disclose t hs D ≠ 0) (D' : Finset ℕ) :
    recvValue E (αU E p σE lx cc) (disclosed hs D') ≤
      recvValue E (αU E p σE lx cc) (disclosed hs D) := by
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => exact absurd rfl hne
    | cons y r => exact ⟨y, r, rfl⟩
  by_cases hy : y.1 = σE
  · obtain rfl := disc_on E σE lx cc hy r hD
    rw [disclosed_empty, R_on_head E p σE lx cc hy (by
      have := recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθ ∅
      rwa [disclosed_empty] at this)]
    exact dopt_on E p σE lx cc H.hSC hy hpt hlen hθ D'
  · by_cases hr : Revealed (y :: r)
    · obtain ⟨θ', hθ'⟩ := hr
      have : θ = θ' := by rw [hθ'] at hθ; simpa using hθ
      subst this
      rw [dval_revealed E p σE lx cc H.hA1 H.hunb H.hc H.hfp1 H.hfp0 H.hv0rev hy hpt hlen hθ' hD]
      exact R_le_max E p σE lx cc H.hA1 H.hunb hy hpt hlen hθ D'
    · exact dopt_nonrev E p σE lx cc H.hA1 H.hunb hy hpt hlen hr hθ hD D'

/-- the disclosure-node continuation of the constructed strategy is optimal state by state -/
theorem expect_disc_opt (H : Hyp E p σE lx cc) {t : ℕ} {hs : Hist Θ} (hne : hs ≠ [])
    (hpt : p t ≠ 0) (hlen : hs.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St hs)
    (σs' : SenderStrategy Θ) :
    expect (σs'.contDisc t hs) (recvValue E (αU E p σE lx cc)) ≤
      expect ((GU E σE lx cc).contDisc t hs) (recvValue E (αU E p σE lx cc)) := by
  have h := disc_optimal E (αU E p σE lx cc) (GU E σE lx cc) σs' t hs (Pi.single θ 1)
    (fun θ' => by by_cases h : θ' = θ <;> simp [h])
    (fun D hD D' => dopt_all H hne hpt hlen hθ hD D')
  simpa [contValueDisc, Pi.single_apply] using h
theorem addRun_of_stop (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) {h : Hist Θ}
    (hs : G.next t h = PMF.pure none) : ∀ n, G.addRun θ t n h = PMF.pure h := by
  intro n
  cases n with
  | zero => rfl
  | succ m => simp only [SenderStrategy.addRun, hs, PMF.pure_bind]

theorem GU_next (t : ℕ) (h : Hist Θ) : (GU E σE lx cc).next t h = nextU σE h := rfl

/-- from an off-path node with budget left, the constructed strategy always ends at a revealed
history -/
theorem reach_revealed {θ : Θ} {t : ℕ} {h : Hist Θ} (hθ : θ ∈ St h) (n : ℕ) (hn : 1 ≤ n)
    {hs : Hist Θ} (hreach : (GU E σE lx cc).addRun θ t n h hs ≠ 0) (hoff : OffHead σE h) :
    Revealed hs := by
  by_cases hr : Revealed h
  · rw [addRun_of_stop _ θ t (by rw [GU_next]; exact nextU_rev σE hr)] at hreach
    obtain rfl := pure_ne hreach; exact hr
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hrev : Revealed (h ++ [(revE, code θ)]) := by
      refine revealed_of_revE ⟨θ, mem_St.2 fun y hy => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact mem_St.1 hθ y hy
      · simp [revE, PMF.pure_apply]
    simp only [SenderStrategy.addRun, GU_next, nextU_off_nr σE hoff hr, PMF.pure_bind] at hreach
    have hrv : revE θ = PMF.pure (code θ) := rfl
    rw [hrv, PMF.pure_bind, addRun_of_stop _ θ t (by rw [GU_next]; exact nextU_rev σE hrev)] at hreach
    obtain rfl := pure_ne hreach; exact hrev

theorem contExp_full (G : SenderStrategy Θ) (θ : Θ) {t : ℕ} {h : Hist Θ} (hlen : h.length = t + 1) :
    G.contExp θ t h = G.contDisc t h := by
  unfold SenderStrategy.contExp
  rw [hlen, Nat.sub_self]
  simp [SenderStrategy.addRun]

/-- **Sequential rationality state by state** at experimenting nodes. -/
theorem eopt_theta (H : Hyp E p σE lx cc) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hpt : p t ≠ 0) (hlen : h.length ≤ t + 1) (hθ : θ ∈ St h) (σs' : SenderStrategy Θ) :
    expect (σs'.contExp θ t h) (recvValue E (αU E p σE lx cc)) ≤
      expect ((GU E σE lx cc).contExp θ t h) (recvValue E (αU E p σE lx cc)) := by
  rcases (Nat.lt_or_ge h.length (t + 1)) with hlt | hge
  swap
  · have hl : h.length = t + 1 := le_antisymm hlen hge
    rw [contExp_full _ θ hl, contExp_full _ θ hl]
    exact expect_disc_opt H hne hpt hlen hθ σs'
  obtain ⟨x, r, rfl⟩ : ∃ x r, h = x :: r := by
    cases h with
    | nil => exact absurd rfl hne
    | cons x r => exact ⟨x, r, rfl⟩
  have hpos : ∀ y ∈ x :: r, y.1 θ y.2 ≠ 0 := mem_St.1 hθ
  by_cases hx : x.1 = σE
  · have hSx : (recvInfo p [x]).Nonempty := by
      have := recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθ ∅
      rwa [disclosed_empty] at this
    refine (expect_contExp_le E _ σs' θ t _ hlen hpos (E.uBar (naiveBelief E [x])) ?_).trans
      (le_expect_of_support _ (bdd_recvValue E _) fun h' hh => ?_)
    · intro hs D hpre hl hp
      obtain ⟨zs, rfl⟩ := hpre
      exact dopt_on E p σE lx cc H.hSC hx hpt hl (mem_St.2 hp) D
    · obtain ⟨hs, D, ⟨zs, rfl⟩, -, -, -, hD, rfl⟩ := contExp_support _ θ t _ hh
      rw [List.cons_append] at hD ⊢
      obtain rfl := disc_on E σE lx cc hx _ hD
      rw [disclosed_empty, R_on_head E p σE lx cc hx hSx]
  · refine (expect_contExp_le E _ σs' θ t _ hlen hpos (max (E.uState θ) (v0L E lx x)) ?_).trans
      (le_expect_of_support _ (bdd_recvValue E _) fun h' hh => ?_)
    · intro hs D hpre hl hp
      obtain ⟨zs, rfl⟩ := hpre
      exact R_le_max E p σE lx cc H.hA1 H.hunb hx hpt hl (mem_St.2 hp) D
    · obtain ⟨hs, D, hpre, hl, hp, hrun, hD, rfl⟩ := contExp_support _ θ t _ hh
      have hrev := reach_revealed hθ _ (by omega) hrun (offHead_cons σE hx r)
      obtain ⟨zs, rfl⟩ := hpre
      rw [List.cons_append] at hD hrev hp ⊢
      obtain ⟨θ', hθ'⟩ := hrev
      have hθm : θ ∈ St (x :: (r ++ zs)) := mem_St.2 (hp hpos)
      have : θ = θ' := by rw [hθ'] at hθm; simpa using hθm
      subst this
      have hl' : (x :: (r ++ zs)).length ≤ t + 1 := by
        simp only [List.length_cons, List.length_append] at hl hlt ⊢; omega
      rw [dval_revealed E p σE lx cc H.hA1 H.hunb H.hc H.hfp1 H.hfp0 H.hv0rev hx hpt hl' hθ' hD]

end Unb

end SelectiveDisclosure


/-! The sender's sequential-rationality conditions of `IsPEBE` for the constructed strategy. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}

theorem node_of_belief {ν : ConditionalLaw (Play Θ)} (hcps : IsCPS p ν) {t : ℕ} {h : Hist Θ}
    (hS : (senderInfo p t h).Nonempty) {θ : Θ} (hb : senderBelief ν p t h θ ≠ 0) :
    p t ≠ 0 ∧ h.length ≤ t + 1 ∧ θ ∈ St h := by
  by_cases hN : (nodeSet p θ t h).Nonempty
  · obtain ⟨P, ⟨hF, hθ, ht, hpre⟩⟩ := hN
    subst hθ ht
    obtain ⟨hp, -, hl, hpos, -⟩ := hF
    exact ⟨hp, (hpre.length_le).trans hl, mem_St.2 fun x hx => hpos x (hpre.subset hx)⟩
  · exfalso; apply hb
    rw [Set.not_nonempty_iff_eq_empty] at hN
    unfold senderBelief
    rw [hN, hcps.empty _ (fun P hP => hP.1) hS]; rfl

theorem disc_of_belief {ν : ConditionalLaw (Play Θ)} (hcps : IsCPS p ν) {t : ℕ} {hs : Hist Θ}
    (hS : (senderDiscInfo p t hs).Nonempty) {θ : Θ} (hb : senderDiscBelief ν p t hs θ ≠ 0) :
    p t ≠ 0 ∧ hs ≠ [] ∧ hs.length ≤ t + 1 ∧ θ ∈ St hs := by
  by_cases hN : (discSet p θ t hs).Nonempty
  · obtain ⟨P, ⟨hF, hθ, ht, rfl⟩⟩ := hN
    subst hθ ht
    obtain ⟨hp, hne, hl, hpos, -⟩ := hF
    exact ⟨hp, hne, hl, mem_St.2 hpos⟩
  · exfalso; apply hb
    rw [Set.not_nonempty_iff_eq_empty] at hN
    unfold senderDiscBelief
    rw [hN, hcps.empty _ (fun P hP => hP.1) hS]; rfl

/-- the experimenting condition of `IsPEBE` -/
theorem exp_cond (H : Hyp E p σE lx cc) {ν : ConditionalLaw (Play Θ)} (hcps : IsCPS p ν)
    (t : ℕ) (h : Hist Θ) (hne : h ≠ []) (hS : (senderInfo p t h).Nonempty)
    (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αU E p σE lx cc) t h (senderBelief ν p t h) ≤
      contValueExp E (GU E σE lx cc) (αU E p σE lx cc) t h (senderBelief ν p t h) := by
  unfold contValueExp
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hb : senderBelief ν p t h θ = 0
  · simp [hb]
  obtain ⟨hpt, hl, hθ⟩ := node_of_belief hcps hS hb
  exact mul_le_mul_of_nonneg_left (eopt_theta H hne hpt hl hθ σs') ENNReal.toReal_nonneg

/-- the disclosure condition of `IsPEBE` -/
theorem disc_cond (H : Hyp E p σE lx cc) {ν : ConditionalLaw (Play Θ)} (hcps : IsCPS p ν)
    (t : ℕ) (hs : Hist Θ) (hS : (senderDiscInfo p t hs).Nonempty)
    (σs' : SenderStrategy Θ) :
    contValueDisc E σs' (αU E p σE lx cc) t hs (senderDiscBelief ν p t hs) ≤
      contValueDisc E (GU E σE lx cc) (αU E p σE lx cc) t hs (senderDiscBelief ν p t hs) := by
  unfold contValueDisc
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hb : senderDiscBelief ν p t hs θ = 0
  · simp [hb]
  obtain ⟨hpt, hne, hl, hθ⟩ := disc_of_belief hcps hS hb
  exact mul_le_mul_of_nonneg_left (expect_disc_opt H hne hpt hl hθ σs') ENNReal.toReal_nonneg

end Unb

end SelectiveDisclosure


/-! The continuation values of the constructed strategy at the first receiver sets. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}

theorem expect_bern {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (g : ℕ → ℝ) :
    expect (bern c) g = c * g 1 + (1 - c) * g 2 := by
  unfold expect
  rw [tsum_eq_sum (s := {1, 2}) (fun o ho => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
    simp [bern_other ho.1 ho.2])]
  rw [Finset.sum_pair (by norm_num), bern_one h0 h1, bern_two h0 h1, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith)]

theorem expect_mixD {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {g : Finset ℕ → ℝ} (hg : Bdd g) :
    expect (mixD c) g = c * g ∅ + (1 - c) * g {1} := by
  unfold mixD
  rw [expect_map _ _ hg, expect_bern h0 h1]
  simp

theorem contExp_on_head {x : Experiment Θ × ℕ} (hx : x.1 = σE) (θ : Θ) (t : ℕ) :
    (GU E σE lx cc).contExp θ t [x] = PMF.pure [x] := by
  unfold SenderStrategy.contExp SenderStrategy.contDisc
  rw [addRun_of_stop _ θ t (by rw [GU_next]; exact nextU_on σE hx [])]
  rw [PMF.pure_bind]
  have : (disclosed [x] : Finset ℕ → Hist Θ) = fun _ => [x] := by
    funext D; exact disclosed_empty x [] ▸ (by simp [disclosed])
  rw [this]; exact PMF.map_const _ _

/-- value of the constructed strategy at the on-path head -/
theorem value_on_head {x : Experiment Θ × ℕ} (hx : x.1 = σE) (θ : Θ) (t : ℕ) :
    expect ((GU E σE lx cc).contExp θ t [x]) (recvValue E (αU E p σE lx cc)) =
      recvValue E (αU E p σE lx cc) [x] := by
  rw [contExp_on_head hx, expect_pure]

theorem disclosed_single' (x : Experiment Θ × ℕ) (D : Finset ℕ) : disclosed [x] D = [x] := by
  simp [disclosed]

/-- value of the constructed strategy at an off-path head -/
theorem value_off_head (H : Hyp E p σE lx cc) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE)
    {θ : Θ} (hθ : x'.1 θ x'.2 ≠ 0) {t : ℕ} (hpt : p t ≠ 0) :
    expect ((GU E σE lx cc).contExp θ t [x']) (recvValue E (αU E p σE lx cc)) =
      if t = 0 then v0L E lx x' else
        cc x' θ * v0L E lx x' + (1 - cc x' θ) * E.uState θ := by
  have hθS : θ ∈ St [x'] := mem_St.2 (by simpa using hθ)
  have hstopval : expect ((GU E σE lx cc).contDisc t [x']) (recvValue E (αU E p σE lx cc)) =
      v0L E lx x' := by
    unfold SenderStrategy.contDisc
    rw [expect_map _ _ (bdd_recvValue E _)]
    have : (recvValue E (αU E p σE lx cc) ∘ disclosed [x']) = fun _ => v0L E lx x' := by
      funext D; simp only [Function.comp, disclosed_single']; exact R_head E p σE lx cc hx
    rw [this, expect_const]
  by_cases hr : Revealed [x']
  · have hst : (GU E σE lx cc).contExp θ t [x'] = (GU E σE lx cc).contDisc t [x'] := by
      unfold SenderStrategy.contExp
      rw [addRun_of_stop _ θ t (by rw [GU_next]; exact nextU_rev σE hr), PMF.pure_bind]
    rw [hst, hstopval]
    obtain ⟨θ', hθ'⟩ := hr
    have : θ = θ' := by rw [hθ'] at hθS; simpa using hθS
    subst this
    have hv := H.hv0rev x' θ hx hθ'
    split_ifs <;> [rfl; (rw [hv]; ring)]
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rw [if_pos rfl, contExp_full _ θ (by simp), hstopval]
  rw [if_neg (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  set hs1 : Hist Θ := [x', (revE, code θ)] with hhs1
  have hrev1 : Revealed hs1 := revealed_rev hθ
  have hrun : (GU E σE lx cc).contExp θ (m + 1) [x'] = (GU E σE lx cc).contDisc (m + 1) hs1 := by
    unfold SenderStrategy.contExp
    have hl : m + 1 + 1 - [x'].length = m + 1 := by simp
    rw [hl]
    simp only [SenderStrategy.addRun, GU_next, nextU_head σE hx hr, PMF.pure_bind]
    have hrv : (revE : Experiment Θ) θ = PMF.pure (code θ) := rfl
    rw [hrv, PMF.pure_bind,
      addRun_of_stop _ θ _ (by rw [GU_next]; exact nextU_rev σE hrev1), PMF.pure_bind]
    rfl
  rw [hrun]
  unfold SenderStrategy.contDisc
  rw [expect_map _ _ (bdd_recvValue E _)]
  have hdisc : (GU E σE lx cc).disclose (m + 1) hs1 = mixD (cc x' θ) := by
    show discU E (v0L E lx) σE cc [x', (revE, code θ)] = _
    rw [discU_main E (v0L E lx) σE cc hx, decode_code]
  have hc := H.hc x' θ
  rw [hdisc, expect_mixD (g := recvValue E (αU E p σE lx cc) ∘ disclosed hs1) hc.1 hc.2
    ⟨_, fun D => abs_recvValue_le E _ _⟩]
  simp only [Function.comp]
  have h1 : disclosed hs1 ∅ = [x'] := disclosed_empty x' _
  have h2 : disclosed hs1 {1} = hs1 := disclosed_all' hs1 {1} (by simp [hhs1])
  rw [h1, h2, R_head E p σE lx cc hx]
  obtain ⟨θ', hθ'⟩ := hrev1
  have hθ1 : θ ∈ St hs1 := mem_St.2 (by
    intro y hy
    simp only [hhs1, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hθ
    · simp [revE, PMF.pure_apply])
  have : θ = θ' := by rw [hθ'] at hθ1; simpa using hθ1
  subst this
  have hne1 : (recvInfo p hs1).Nonempty := by
    have := recv_nonempty_of p hpt (by simp [hhs1]) (by simp [hhs1]) hθ1 {1}
    rwa [h2] at this
  rw [R_revealed E p σE lx cc H.hA1 hx (by simp) hne1 hθ']

end Unb

end SelectiveDisclosure


/-! Region decomposition: every Bayes-plausible distribution of beliefs is weakly improved by a
finitely supported one that puts one barycentre in each best-reply region. Hence the unique optimal
experiment is finitely supported. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

section Regions

variable (E : Environment Θ A)

/-- lexicographic key `(uˢ(a), index of a)` -/
noncomputable def akey (a : A) : ℝ ×ₗ ℕ := toLex (E.us a, ((Fintype.equivFin A) a : ℕ))

theorem akey_inj : Function.Injective (akey E) := by
  intro a a' h
  have h2 := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) h
  simp only [akey, ofLex_toLex] at h2
  exact (Fintype.equivFin A).injective (Fin.ext h2)

theorem akey_lt_of_us_lt {a a' : A} (h : E.us a < E.us a') : akey E a < akey E a' :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- `S_a`: the beliefs at which `a` is the key-maximal receiver best reply -/
def region (a : A) : Set (Belief Θ) :=
  {π | a ∈ E.Astar (π : Θ → ℝ) ∧ ∀ a', akey E a < akey E a' → a' ∉ E.Astar (π : Θ → ℝ)}

theorem measurableSet_region (a : A) : MeasurableSet (region E a) := by
  have : region E a = {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} ∩
      ⋂ a' ∈ (Finset.univ.filter fun a' => akey E a < akey E a'),
        {π : Belief Θ | a' ∈ E.Astar (π : Θ → ℝ)}ᶜ := by
    ext π; simp [region]
  rw [this]
  exact (isClosed_astar E a).measurableSet.inter
    (Finset.measurableSet_biInter _ fun a' _ => (isClosed_astar E a').measurableSet.compl)

theorem region_disjoint : Pairwise (Function.onFun Disjoint (region E)) := by
  intro a a' hne
  refine Set.disjoint_left.2 fun π h1 h2 => ?_
  rcases lt_trichotomy (akey E a) (akey E a') with h | h | h
  · exact h1.2 a' h h2.1
  · exact hne (akey_inj E h)
  · exact h2.2 a h h1.1

theorem region_cover [Nonempty A] (π : Belief Θ) : ∃ a, π ∈ region E a := by
  classical
  have hne : (Finset.univ.filter fun a => a ∈ E.Astar (π : Θ → ℝ)).Nonempty := by
    obtain ⟨a, ha⟩ := astar_nonempty E (π : Θ → ℝ)
    exact ⟨a, by simpa using ha⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (akey E) hne
  refine ⟨a, by simpa using ha, fun a' hlt ha' => ?_⟩
  exact absurd (hmax a' (by simpa using ha')) (not_le.2 hlt)

theorem iUnion_region [Nonempty A] : ⋃ a, region E a = Set.univ :=
  Set.eq_univ_of_forall fun π => Set.mem_iUnion.2 (region_cover E π)

theorem uBar_region [Nonempty A] {a : A} {π : Belief Θ} (h : π ∈ region E a) :
    E.uBar (π : Θ → ℝ) = E.us a := by
  obtain ⟨a0, ha0, he⟩ := uBar_mem E (π : Θ → ℝ)
  refine le_antisymm ?_ (us_le_uBar E h.1)
  rw [← he]
  by_contra hc; push_neg at hc
  exact h.2 a0 (akey_lt_of_us_lt E hc) ha0

end Regions

section Integrability

theorem integrable_coord (σ : ProbabilityMeasure (Belief Θ)) (θ : Θ) :
    Integrable (fun π : Belief Θ => (π : Θ → ℝ) θ) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (continuous_coord θ).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact coord_abs_le π θ)

theorem measurable_uBar [Nonempty A] (E : Environment Θ A) :
    Measurable fun π : Belief Θ => E.uBar (π : Θ → ℝ) :=
  measurable_of_Ici fun c => (isClosed_uBar_ge E c).measurableSet

theorem integrable_uBar [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ)) :
    Integrable (fun π : Belief Θ => E.uBar (π : Θ → ℝ)) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (measurable_uBar E).aestronglyMeasurable (usBound E)
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le E _)

theorem integrable_recvPayoff (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ)) (a : A) :
    Integrable (fun π : Belief Θ => E.recvPayoff (π : Θ → ℝ) a) (σ : Measure (Belief Θ)) := by
  unfold Environment.recvPayoff
  exact integrable_finsetSum _ fun θ _ => (integrable_coord σ θ).mul_const _

end Integrability

section Decomp

variable [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ))

/-- `m_a = σ(S_a)` -/
noncomputable def mass (a : A) : ENNReal := (σ : Measure (Belief Θ)) (region E a)

theorem sum_mass : ∑ a, mass E σ a = 1 := by
  unfold mass
  have := measure_biUnion_finset (μ := (σ : Measure (Belief Θ))) (s := Finset.univ)
    (f := region E) ((region_disjoint E).set_pairwise _) (fun a _ => measurableSet_region E a)
  rw [← this]; simp only [Finset.mem_univ, Set.iUnion_true]; rw [iUnion_region, measure_univ]

theorem mass_ne_top (a : A) : mass E σ a ≠ ⊤ := measure_ne_top _ _

/-- the barycentre of `σ` on `S_a` (the prior if `S_a` is null) -/
noncomputable def bary (a : A) (θ : Θ) : ℝ :=
  if mass E σ a = 0 then E.π0 θ
  else (∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ))) / (mass E σ a).toReal

theorem mass_mul_bary (a : A) (θ : Θ) :
    (mass E σ a).toReal * bary E σ a θ =
      ∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ)) := by
  unfold bary
  split_ifs with h
  · rw [h, setIntegral_measure_zero _ h]; simp
  · have : (mass E σ a).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h, mass_ne_top E σ a⟩
    field_simp

theorem setIntegral_sum_coord (a : A) :
    ∑ θ, ∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ)) = (mass E σ a).toReal := by
  rw [← integral_finsetSum _ fun θ _ => (integrable_coord σ θ).integrableOn]
  have : ∀ π : Belief Θ, ∑ θ, (π : Θ → ℝ) θ = 1 := fun π => π.2.2
  simp_rw [this]
  rw [setIntegral_const, smul_eq_mul, mul_one]; rfl

theorem bary_mem (a : A) : bary E σ a ∈ stdSimplex ℝ Θ := by
  by_cases h : mass E σ a = 0
  · have : bary E σ a = E.π0 := by funext θ; simp [bary, h]
    rw [this]; exact prior_simplex E
  · have hm : 0 < (mass E σ a).toReal := ENNReal.toReal_pos h (mass_ne_top E σ a)
    have hb : ∀ θ, bary E σ a θ =
        (∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ))) / (mass E σ a).toReal :=
      fun θ => by simp [bary, h]
    refine ⟨fun θ => ?_, ?_⟩
    · rw [hb]
      exact div_nonneg (setIntegral_nonneg (measurableSet_region E a) fun π _ => π.2.1 θ) hm.le
    · simp_rw [hb]
      rw [← Finset.sum_div, setIntegral_sum_coord, div_self hm.ne']

/-- the barycentre as a belief -/
noncomputable def baryB (a : A) : Belief Θ := ⟨bary E σ a, bary_mem E σ a⟩

theorem recvPayoff_bary (a a' : A) :
    (mass E σ a).toReal * E.recvPayoff (bary E σ a) a' =
      ∫ π in region E a, E.recvPayoff (π : Θ → ℝ) a' ∂(σ : Measure (Belief Θ)) := by
  unfold Environment.recvPayoff
  rw [Finset.mul_sum, integral_finsetSum _ fun θ _ =>
    ((integrable_coord σ θ).mul_const _).integrableOn]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← mul_assoc, mass_mul_bary, integral_mul_const]

theorem astar_bary (a : A) (h : mass E σ a ≠ 0) : a ∈ E.Astar (bary E σ a) := by
  intro a'
  have hm : 0 < (mass E σ a).toReal := ENNReal.toReal_pos h (mass_ne_top E σ a)
  refine le_of_mul_le_mul_left ?_ hm
  rw [recvPayoff_bary, recvPayoff_bary]
  exact setIntegral_mono_on (integrable_recvPayoff E σ a').integrableOn
    (integrable_recvPayoff E σ a).integrableOn (measurableSet_region E a) fun π hπ => hπ.1 a'

/-- the law of the barycentres -/
noncomputable def massPMF : PMF A := PMF.ofFintype (mass E σ) (sum_mass E σ)

theorem massPMF_apply (a : A) : massPMF E σ a = mass E σ a := rfl

/-- the finitely supported improvement `Σ_a m_a δ_{b_a}` -/
noncomputable def decomp : ProbabilityMeasure (Belief Θ) :=
  ofPMF ((massPMF E σ).map (baryB E σ))

theorem integral_region_sum {f : Belief Θ → ℝ} (hf : Integrable f (σ : Measure (Belief Θ))) :
    ∑ a, ∫ π in region E a, f π ∂(σ : Measure (Belief Θ)) = ∫ π, f π ∂(σ : Measure (Belief Θ)) := by
  rw [← integral_iUnion_fintype (measurableSet_region E) (region_disjoint E)
    (fun a => hf.integrableOn), iUnion_region E, setIntegral_univ]

theorem decomp_bp (hσ : E.BayesPlausible σ) : E.BayesPlausible (decomp E σ) := by
  refine bayesPlausible_ofPMF E _ fun θ => ?_
  rw [expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype]
  show ∑ a, (mass E σ a).toReal * bary E σ a θ = E.π0 θ
  simp_rw [mass_mul_bary]
  rw [integral_region_sum E σ (integrable_coord σ θ), hσ θ]

theorem decomp_ge : E.expUBar σ ≤ E.expUBar (decomp E σ) := by
  unfold decomp
  rw [expUBar_ofPMF, expect_map _ _ ⟨usBound E, fun π => abs_uBar_le E _⟩, expect_fintype]
  unfold Environment.expUBar
  rw [← integral_region_sum E σ (integrable_uBar E σ)]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Function.comp, massPMF_apply, baryB]
  have hS : ∫ π in region E a, E.uBar (π : Θ → ℝ) ∂(σ : Measure (Belief Θ)) =
      (mass E σ a).toReal * E.us a := by
    rw [setIntegral_congr_fun (measurableSet_region E a) (fun π hπ => uBar_region E hπ),
      setIntegral_const, smul_eq_mul]; rfl
  rw [hS]
  by_cases h : mass E σ a = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (us_le_uBar E (astar_bary E σ a h)) ENNReal.toReal_nonneg

/-- **The unique optimal experiment is finitely supported**: it equals the law of finitely many
barycentres `b_a`, each having `a` as a receiver best reply whenever it carries mass. -/
theorem unique_optimal_finite {σstar : ProbabilityMeasure (Belief Θ)}
    (hA2 : E.IsUniqueOptimal σstar) :
    ∃ (q : PMF A) (b : A → Belief Θ), (∀ a, q a ≠ 0 → a ∈ E.Astar (b a : Θ → ℝ)) ∧
      σstar = ofPMF (q.map b) := by
  refine ⟨massPMF E σstar, baryB E σstar, fun a ha => astar_bary E σstar a ha, ?_⟩
  have hbp := decomp_bp E σstar hA2.1.1
  have hge := decomp_ge E σstar
  have hle := le_Vbar E (decomp E σstar) hbp
  rw [hA2.1.2] at hge
  exact (hA2.2 _ ⟨hbp, le_antisymm hle hge⟩).symm

end Decomp

end Infra

end SelectiveDisclosure


/-! Realizing the commitment value at any belief by a concrete experiment. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- an injective coding of actions as outcomes -/
noncomputable def encA (a : A) : ℕ := (Fintype.equivFin A a : ℕ)

theorem encA_inj : Function.Injective (encA (A := A)) := by
  intro a a' h
  exact (Fintype.equivFin A).injective (Fin.ext h)

section Real

variable [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
  (σ : ProbabilityMeasure (Belief Θ)) (hσ : IsSplitOf μ σ)

include hσ in
theorem mass_bary_sum (θ : Θ) : ∑ a, (mass E σ a).toReal * bary E σ a θ = μ θ := by
  simp_rw [mass_mul_bary]
  rw [integral_region_sum E σ (integrable_coord σ θ), hσ θ]

theorem mass_toReal_sum : ∑ a, (mass E σ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => mass_ne_top E σ a), sum_mass, ENNReal.toReal_one]

theorem mb_nonneg (a : A) (θ : Θ) : 0 ≤ (mass E σ a).toReal * bary E σ a θ :=
  mul_nonneg ENNReal.toReal_nonneg ((bary_mem E σ a).1 θ)

include hσ in
theorem mb_eq_zero {θ : Θ} (h : μ θ = 0) (a : A) : (mass E σ a).toReal * bary E σ a θ = 0 := by
  have := mass_bary_sum E σ hσ θ
  rw [h] at this
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mb_nonneg E σ a θ)).1 this a
    (Finset.mem_univ a)

include hσ hμ in
theorem realW_sum (θ : Θ) (hθ : 0 < μ θ) :
    ∑ a, ENNReal.ofReal ((mass E σ a).toReal * bary E σ a θ / μ θ) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (mb_nonneg E σ a θ) hθ.le),
    ← Finset.sum_div, mass_bary_sum E σ hσ θ, div_self hθ.ne', ENNReal.ofReal_one]

open Classical in
/-- the experiment realizing the split `σ` (one outcome per best-reply region) -/
noncomputable def realX : Experiment Θ := fun θ =>
  if hθ : 0 < μ θ then
    (PMF.ofFintype (fun a => ENNReal.ofReal ((mass E σ a).toReal * bary E σ a θ / μ θ))
      (realW_sum E hμ σ hσ θ hθ)).map encA
  else PMF.pure 0

theorem map_inj_apply {X Y : Type*} {f : X → Y} (hf : Function.Injective f) (q : PMF X) (x : X) :
    (q.map f) (f x) = q x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    rw [if_neg (hf.ne hy).symm]

theorem realX_mul (θ : Θ) (a : A) :
    μ θ * (realX E hμ σ hσ θ (encA a)).toReal = (mass E σ a).toReal * bary E σ a θ := by
  unfold realX
  by_cases hθ : 0 < μ θ
  · rw [dif_pos hθ, map_inj_apply encA_inj, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (mb_nonneg E σ a θ) hθ.le)]
    field_simp
  · have h0 : μ θ = 0 := le_antisymm (not_lt.1 hθ) (hμ.1 θ)
    rw [dif_neg hθ, h0, zero_mul, mb_eq_zero E σ hσ h0 a]

theorem realX_mul_out (θ : Θ) (s : ℕ) (hs : s ∉ Set.range (encA (A := A))) :
    μ θ * (realX E hμ σ hσ θ s).toReal = 0 := by
  unfold realX
  by_cases hθ : 0 < μ θ
  · rw [dif_pos hθ, PMF.map_apply, ENNReal.tsum_eq_zero.2]
    · simp
    · intro a; rw [if_neg]; exact fun h => hs ⟨a, h.symm⟩
  · have h0 : μ θ = 0 := le_antisymm (not_lt.1 hθ) (hμ.1 θ)
    rw [dif_neg hθ, h0, zero_mul]

theorem probOut_realX (a : A) : probOut μ (realX E hμ σ hσ) (encA a) = (mass E σ a).toReal := by
  unfold probOut
  simp_rw [realX_mul E hμ σ hσ]
  rw [← Finset.mul_sum, (bary_mem E σ a).2, mul_one]

theorem postOf_realX (a : A) (ha : mass E σ a ≠ 0) :
    postOf μ (realX E hμ σ hσ) (encA a) = bary E σ a := by
  funext θ
  have hm : (mass E σ a).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨ha, mass_ne_top E σ a⟩
  unfold postOf
  change μ θ * _ / probOut μ (realX E hμ σ hσ) (encA a) = _
  rw [realX_mul, probOut_realX]
  field_simp

/-- the value of the realized experiment is the decomposition value -/
theorem value_realX :
    ∑' s, probOut μ (realX E hμ σ hσ) s * E.uBar (postOf μ (realX E hμ σ hσ) s) =
      ∑ a, (mass E σ a).toReal * E.uBar (bary E σ a) := by
  have hsupp : Function.support (fun s => probOut μ (realX E hμ σ hσ) s *
      E.uBar (postOf μ (realX E hμ σ hσ) s)) ⊆ Set.range (encA (A := A)) := by
    intro s hs
    by_contra hc
    apply hs
    have : probOut μ (realX E hμ σ hσ) s = 0 :=
      Finset.sum_eq_zero fun θ _ => realX_mul_out E hμ σ hσ θ s hc
    simp [this]
  rw [← encA_inj.tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [probOut_realX]
  by_cases ha : mass E σ a = 0
  · simp [ha]
  · rw [postOf_realX E hμ σ hσ a ha]

end Real

theorem abs_cavU_le' [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    |E.cavU μ| ≤ usBound E := by
  obtain ⟨σ, -, hσ⟩ := cavU_attained E hμ
  have h1 : E.cavU μ ≤ usBound E := hσ ▸ expUBar_le_bound E σ
  have h2 : E.uBar μ ≤ E.cavU μ := uBar_le_cavU E hμ
  have h3 := abs_uBar_le E μ
  rw [abs_le] at h3 ⊢
  exact ⟨by linarith, h1⟩

/-- **Realizing the commitment value.** At every belief `μ` some experiment `e` attains the
commitment value through the posteriors it induces: `Σ_s P(s) ū(μ_s) = cavU(μ)`. -/
theorem exists_realizing [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ}
    (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ e : Experiment Θ, ∑' s, probOut μ e s * E.uBar (postOf μ e s) = E.cavU μ := by
  obtain ⟨σ, hσ, hval⟩ := cavU_attained E hμ
  refine ⟨realX E hμ σ hσ, le_antisymm ?_ ?_⟩
  · -- at most the commitment value (Jensen)
    refine le_trans ?_ (cavU_jensen E hμ (realX E hμ σ hσ))
    refine Summable.tsum_le_tsum (fun s => ?_) ?_ ?_
    · by_cases hP : probOut μ (realX E hμ σ hσ) s = 0
      · simp [hP]
      · exact mul_le_mul_of_nonneg_left (uBar_le_cavU E (postOf_simplex hμ hP))
          (probOut_nonneg hμ _ s)
    · refine Summable.of_norm_bounded ((summable_probOut μ (realX E hμ σ hσ)).mul_right (usBound E)) fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hμ _ s)]
      exact mul_le_mul_of_nonneg_left (abs_uBar_le E _) (probOut_nonneg hμ _ s)
    · refine Summable.of_norm_bounded ((summable_probOut μ (realX E hμ σ hσ)).mul_right (usBound E)) fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hμ _ s)]
      by_cases hP : probOut μ (realX E hμ σ hσ) s = 0
      · simp [hP]
      · exact mul_le_mul_of_nonneg_left (abs_cavU_le' E (postOf_simplex hμ hP))
          (probOut_nonneg hμ _ s)
  · -- at least the commitment value (the decomposition improves `σ`)
    rw [value_realX, ← hval]
    have h := decomp_ge E σ
    unfold decomp at h
    rw [expUBar_ofPMF, expect_map _ _ ⟨usBound E, fun π => abs_uBar_le E _⟩, expect_fintype] at h
    exact h

end Infra

end SelectiveDisclosure


/-! The ex-ante bound: the split of a deviation outcome into the concealment belief and the
revealed states. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


open MeasureTheory

namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]

/-- a finite mixture of beliefs is a split: `Σ wᵢ ū(μᵢ) ≤ cavU(Σ wᵢ μᵢ)` -/
theorem finmix_le_cavU {ι : Type*} [Fintype ι] (E : Environment Θ A) (w : ι → ℝ)
    (μ : ι → Θ → ℝ) {ν : Θ → ℝ} (hν : ν ∈ stdSimplex ℝ Θ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hμ : ∀ i, w i ≠ 0 → μ i ∈ stdSimplex ℝ Θ)
    (hbar : ∀ θ, ∑ i, w i * μ i θ = ν θ) :
    ∑ i, w i * E.uBar (μ i) ≤ E.cavU ν := by
  classical
  let b : ι → Belief Θ := fun i => if h : μ i ∈ stdSimplex ℝ Θ then ⟨μ i, h⟩ else ⟨ν, hν⟩
  have hb : ∀ i, w i ≠ 0 → (b i : Θ → ℝ) = μ i := fun i hi => by simp only [b, dif_pos (hμ i hi)]; rfl
  have hsum : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]
  let q : PMF ι := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) hsum
  have hq : ∀ i, (q i).toReal = w i := fun i => by
    simp [q, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 i)]
  have key : ∀ f : Belief Θ → ℝ, Bdd f → expect (q.map b) f = ∑ i, w i * f (b i) := by
    intro f hf
    rw [expect_map _ _ hf, expect_fintype]
    simp only [hq, Function.comp]
  have hsplit : IsSplitOf ν (ofPMF (q.map b)) := by
    intro θ
    have hbd : Bdd fun π : Belief Θ => (π : Θ → ℝ) θ := ⟨1, fun π => belief_coord_le π θ⟩
    unfold ofPMF; simp only [ProbabilityMeasure.coe_mk]
    rw [integral_pmf _ hbd, key _ hbd, ← hbar θ]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · rw [hb i hi]
  have h := le_cavU E hsplit
  rw [expUBar_ofPMF, key _ ⟨usBound E, fun π => abs_uBar_le E _⟩] at h
  refine Eq.trans_le ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · rw [hb i hi]

theorem naiveLik_single (E : Environment Θ A) (x : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E [x] θ = E.π0 θ * (x.1 θ x.2).toReal := by
  simp [naiveLik]

theorem naiveBelief_single (E : Environment Θ A) (x : Experiment Θ × ℕ) :
    naiveBelief E [x] = postOf E.π0 x.1 x.2 := by
  funext θ
  simp [naiveBelief, naiveLik, postOf]

variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}

open Classical in
variable (E p σE lx cc) in
/-- the type-averaged continuation value at a head `x'` in state `θ` -/
noncomputable def Fmix (θ : Θ) (x' : Experiment Θ × ℕ) : ℝ :=
  if x'.1 = σE then recvValue E (αU E p σE lx cc) [x'] else
    ((p 0).toReal + (1 - (p 0).toReal) * cc x' θ) * v0L E lx x' +
      (1 - (p 0).toReal) * (1 - cc x' θ) * E.uState θ

theorem exists_pos_type (p : PMF ℕ) : ∃ t, p t ≠ 0 := by
  obtain ⟨t, ht⟩ := p.support_nonempty; exact ⟨t, ht⟩

theorem p0_le_one (p : PMF ℕ) : (p 0).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one 0)

theorem headmix_le (H : Hyp E p σE lx cc)
    (hv : ∀ x' : Experiment Θ × ℕ, x'.1 ≠ σE → ¬ Revealed [x'] →
      v0L E lx x' ≤ E.uBar (betaH E (p 0).toReal x' (cc x')))
    (x' : Experiment Θ × ℕ) :
    ∑ θ, E.π0 θ * (x'.1 θ x'.2).toReal * Fmix E p σE lx cc θ x' ≤
      probOut E.π0 x'.1 x'.2 * E.cavU (postOf E.π0 x'.1 x'.2) := by
  have hπ := prior_simplex E
  set w : Θ → ℝ := fun θ => E.π0 θ * (x'.1 θ x'.2).toReal with hw
  have hw0 : ∀ θ, 0 ≤ w θ := fun θ => mul_nonneg (hπ.1 θ) ENNReal.toReal_nonneg
  set m := probOut E.π0 x'.1 x'.2 with hm
  have hmw : m = ∑ θ, w θ := rfl
  by_cases hm0 : m = 0
  · have hz : ∀ θ, w θ = 0 := fun θ => term_eq_zero hπ hm0 θ
    rw [hm0, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun θ _ => ?_)
    rw [show E.π0 θ * (x'.1 θ x'.2).toReal = w θ from rfl, hz θ, zero_mul]
  have hpost := postOf_simplex hπ hm0
  have hmpos : 0 < m := lt_of_le_of_ne (probOut_nonneg hπ _ _) (Ne.symm hm0)
  have hpostw : ∀ θ, postOf E.π0 x'.1 x'.2 θ = w θ / m := fun θ => rfl
  obtain ⟨θ0, hθ0⟩ : ∃ θ, w θ ≠ 0 := by
    by_contra hc; push_neg at hc; exact hm0 (by rw [hmw]; simp [hc])
  have hSof : ∀ θ, w θ ≠ 0 → θ ∈ St [x'] := fun θ hθ => mem_St.2 (by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy
    intro h0; apply hθ; simp [w, h0])
  have hθ0S := hSof θ0 hθ0
  by_cases hx : x'.1 = σE
  · have hF : ∀ θ, Fmix E p σE lx cc θ x' = recvValue E (αU E p σE lx cc) [x'] := fun θ => by
      simp [Fmix, hx]
    simp_rw [hF]
    rw [← Finset.sum_mul]
    change m * _ ≤ _
    refine mul_le_mul_of_nonneg_left ?_ hmpos.le
    obtain ⟨t, hpt⟩ := exists_pos_type p
    have hne : (recvInfo p [x']).Nonempty := by
      have := recv_nonempty_of p hpt (List.cons_ne_nil _ _) (by simp) hθ0S ∅
      rwa [disclosed_single'] at this
    rw [R_on_head E p σE lx cc hx hne, naiveBelief_single]
    exact uBar_le_cavU E hpost
  -- off-path head
  set p0 := (p 0).toReal with hp0def
  have hp00 : 0 ≤ p0 := ENNReal.toReal_nonneg
  have hp01 : p0 ≤ 1 := p0_le_one p
  set c := cc x' with hcdef
  have hc := fun θ => H.hc x' θ
  set a : Θ → ℝ := fun θ => w θ * (p0 + (1 - p0) * c θ) with ha
  set b : Θ → ℝ := fun θ => w θ * ((1 - p0) * (1 - c θ)) with hb
  have ha0 : ∀ θ, 0 ≤ a θ := fun θ => mul_nonneg (hw0 θ) (by
    have := (hc θ).1; nlinarith)
  have hb0 : ∀ θ, 0 ≤ b θ := fun θ => mul_nonneg (hw0 θ) (mul_nonneg (by linarith)
    (by linarith [(hc θ).2]))
  have hab : ∀ θ, a θ + b θ = w θ := fun θ => by simp only [ha, hb]; ring
  set As := ∑ θ, a θ with hAs
  have hAs0 : 0 ≤ As := Finset.sum_nonneg fun θ _ => ha0 θ
  set β := betaH E p0 x' c with hβdef
  have hβ : ∀ θ, β θ = a θ / As := by
    intro θ
    have hcl : ∀ θ', max 0 (min 1 (c θ')) = c θ' := fun θ' => by
      rw [min_eq_right (hc θ').2, max_eq_right (hc θ').1]
    simp only [hβdef, betaH, naiveLik_single, hcl]
    rfl
  have hAβ : ∀ θ, As * β θ = a θ := by
    intro θ
    rw [hβ]
    by_cases h0 : As = 0
    · rw [h0, zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun θ _ => ha0 θ).1 h0 θ (Finset.mem_univ θ)).symm
    · field_simp
  -- the left side
  have hL : ∑ θ, E.π0 θ * (x'.1 θ x'.2).toReal * Fmix E p σE lx cc θ x' =
      As * v0L E lx x' + ∑ θ, b θ * E.uState θ := by
    simp only [Fmix, if_neg hx, hAs, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [ha, hb, hw]; ring
  rw [hL]
  -- the concealment value is at most ū(β)
  have hvA : As * v0L E lx x' ≤ As * E.uBar β := by
    by_cases h0 : As = 0
    · rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hAs0
    by_cases hr : Revealed [x']
    · obtain ⟨θs, hθs⟩ := hr
      have hz : ∀ θ, θ ≠ θs → a θ = 0 := by
        intro θ hne
        by_contra hne'
        have : w θ ≠ 0 := fun h => hne' (by simp [ha, h])
        have := hSof θ this
        rw [hθs, Finset.mem_singleton] at this
        exact hne this
      have hβs : β = Pi.single θs 1 := by
        funext θ
        rw [hβ]
        by_cases hθ : θ = θs
        · subst hθ
          have : As = a θ := by
            rw [hAs, Finset.sum_eq_single θ (fun θ' _ h => hz θ' h) (by simp)]
          rw [Pi.single_eq_same, this, div_self (this ▸ h0)]
        · rw [Pi.single_eq_of_ne hθ, hz θ hθ, zero_div]
      rw [hβs, H.hv0rev x' θs hx hθs]
      rfl
    · exact hv x' hx hr
  -- the split
  have hsplit := finmix_le_cavU (ι := Option Θ) E
    (fun i => Option.elim i (As / m) fun θ => b θ / m)
    (fun i => Option.elim i β fun θ => Pi.single θ 1) hpost
    (fun i => by
      cases i with
      | none => exact div_nonneg hAs0 hmpos.le
      | some θ => exact div_nonneg (hb0 θ) hmpos.le)
    (by
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [← Finset.sum_div, ← add_div, hAs, ← Finset.sum_add_distrib]
      simp_rw [hab]
      rw [← hmw, div_self hm0])
    (fun i hi => by
      cases i with
      | none =>
        have h0 : As ≠ 0 := fun h => hi (by simp [h])
        refine ⟨fun θ => by show 0 ≤ β θ; rw [hβ]; exact div_nonneg (ha0 θ) hAs0, ?_⟩
        show ∑ θ, β θ = 1
        simp_rw [hβ]
        rw [← Finset.sum_div, ← hAs, div_self h0]
      | some θ => exact single_mem_stdSimplex ℝ θ)
    (fun θ => by
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [hpostw]
      have hs : ∑ θ', b θ' / m * (Pi.single θ' (1 : ℝ) : Θ → ℝ) θ = b θ / m := by
        rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [Pi.single_apply, Ne.symm h])
          (by simp)]
        rw [Pi.single_eq_same, mul_one]
      rw [hs, div_mul_eq_mul_div, hAβ, ← add_div, hab])
  rw [Fintype.sum_option] at hsplit
  simp only [Option.elim] at hsplit
  have hm' : m * (As / m * E.uBar β + ∑ θ, b θ / m * E.uBar (Pi.single θ 1)) =
      As * E.uBar β + ∑ θ, b θ * E.uState θ := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun θ _ => ?_
      unfold Environment.uState
      field_simp
  calc As * v0L E lx x' + ∑ θ, b θ * E.uState θ
      ≤ As * E.uBar β + ∑ θ, b θ * E.uState θ := by linarith
    _ = m * (As / m * E.uBar β + ∑ θ, b θ / m * E.uBar (Pi.single θ 1)) := hm'.symm
    _ ≤ m * E.cavU (postOf E.π0 x'.1 x'.2) := mul_le_mul_of_nonneg_left hsplit hmpos.le

end Unb

end SelectiveDisclosure


/-! Ex-ante optimality of the constructed strategy: every sender strategy earns at most `V̄`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


open MeasureTheory

namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}

theorem abs_convex_le {c a b B : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |c * a + (1 - c) * b| ≤ B := by
  rw [abs_le] at *
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem abs_v0L_le (E : Environment Θ A) (lx : Experiment Θ × ℕ → PMF A) (x' : Experiment Θ × ℕ) :
    |v0L E lx x'| ≤ usBound E :=
  abs_recvValue_le E (fun _ => lx x') []

theorem abs_uState_le (E : Environment Θ A) (θ : Θ) : |E.uState θ| ≤ usBound E :=
  abs_uBar_le E _

theorem expect_lin {X : Type*} (q : PMF X) {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) (a b : ℝ) :
    expect q (fun x => a * f x + b * g x) = a * expect q f + b * expect q g := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  rw [expect_add q ⟨|a| * Cf, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCf x) (abs_nonneg a)⟩
    ⟨|b| * Cg, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCg x) (abs_nonneg b)⟩,
    expect_smul, expect_smul]

theorem expect_finsum {X ι : Type*} [Fintype ι] (q : PMF X) (f : ι → X → ℝ) (hf : ∀ i, Bdd (f i)) :
    expect q (fun x => ∑ i, f i x) = ∑ i, expect q (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i _ => summable_mul q (hf i)

theorem tsum_ite0 (p : PMF ℕ) (a b : ℝ) :
    ∑' t, (p t).toReal * (if t = 0 then a else b) = (p 0).toReal * a + (1 - (p 0).toReal) * b := by
  have h : ∀ t, (p t).toReal * (if t = 0 then a else b) =
      (p t).toReal * b + (if t = 0 then (p 0).toReal * (a - b) else 0) := by
    intro t; split_ifs with ht
    · subst ht; ring
    · ring
  simp_rw [h]
  rw [((pmf_summable_toReal p).mul_right b).tsum_add (summable_of_ne_finset_zero
      (s := {0}) (fun t ht => by simp at ht; simp [ht])), tsum_mul_right, pmf_tsum_toReal,
    tsum_ite_eq]
  ring

open Classical in
variable (E p σE lx cc) in
/-- the constructed strategy's value after the head `x'` for type `t` in state `θ` -/
noncomputable def Gv (θ : Θ) (t : ℕ) (x' : Experiment Θ × ℕ) : ℝ :=
  if x'.1 = σE then recvValue E (αU E p σE lx cc) [x'] else
    if t = 0 then v0L E lx x' else cc x' θ * v0L E lx x' + (1 - cc x' θ) * E.uState θ

theorem Gv_bound (H : Hyp E p σE lx cc) (θ : Θ) (t : ℕ) (x' : Experiment Θ × ℕ) :
    |Gv E p σE lx cc θ t x'| ≤ usBound E := by
  unfold Gv; split_ifs
  · exact abs_recvValue_le E _ _
  · exact abs_v0L_le E lx x'
  · exact abs_convex_le (H.hc x' θ).1 (H.hc x' θ).2 (abs_v0L_le E lx x') (abs_uState_le E θ)

theorem Gv_succ (θ : Θ) {t : ℕ} (ht : t ≠ 0) : Gv E p σE lx cc θ t = Gv E p σE lx cc θ 1 := by
  funext x'; unfold Gv; simp [ht]

theorem value_head (H : Hyp E p σE lx cc) {x' : Experiment Θ × ℕ} {θ : Θ}
    (hθ : x'.1 θ x'.2 ≠ 0) {t : ℕ} (hpt : p t ≠ 0) :
    expect ((GU E σE lx cc).contExp θ t [x']) (recvValue E (αU E p σE lx cc)) =
      Gv E p σE lx cc θ t x' := by
  unfold Gv
  by_cases hx : x'.1 = σE
  · rw [if_pos hx, value_on_head hx]
  · rw [if_neg hx, value_off_head H hx hθ hpt]

theorem Gv_mix (θ : Θ) (x' : Experiment Θ × ℕ) :
    (p 0).toReal * Gv E p σE lx cc θ 0 x' + (1 - (p 0).toReal) * Gv E p σE lx cc θ 1 x' =
      Fmix E p σE lx cc θ x' := by
  unfold Gv Fmix
  by_cases hx : x'.1 = σE
  · simp only [hx, if_true]; ring
  · simp only [hx, if_false, if_true, one_ne_zero]; ring

theorem Fmix_bound (H : Hyp E p σE lx cc) (θ : Θ) (x' : Experiment Θ × ℕ) :
    |Fmix E p σE lx cc θ x'| ≤ usBound E := by
  rw [← Gv_mix]
  exact abs_convex_le ENNReal.toReal_nonneg (p0_le_one p) (Gv_bound H θ 0 x') (Gv_bound H θ 1 x')

/-- **Ex-ante optimality**: no sender strategy earns more than `V̄` against the constructed
receiver strategy. -/
theorem payoff_le (H : Hyp E p σE lx cc)
    (hv : ∀ x' : Experiment Θ × ℕ, x'.1 ≠ σE → ¬ Revealed [x'] →
      v0L E lx x' ≤ E.uBar (betaH E (p 0).toReal x' (cc x')))
    (σs' : SenderStrategy Θ) :
    senderPayoff E p σs' (αU E p σE lx cc) ≤ E.Vbar := by
  set R := recvValue E (αU E p σE lx cc) with hRdef
  have hR : Bdd R := bdd_recvValue E _
  set B := usBound E with hB
  have hRb : ∀ h, |R h| ≤ B := fun h => abs_recvValue_le E _ h
  set Y : Θ → ℕ → ℝ := fun θ t =>
    expect σs'.init (fun σ0 => expect (σ0 θ) (fun s => Gv E p σE lx cc θ t (σ0, s))) with hY
  have hYb : ∀ θ t, |Y θ t| ≤ B := fun θ t =>
    abs_expect_le _ fun σ0 => abs_expect_le _ fun s => Gv_bound H θ t (σ0, s)
  have hstep : ∀ θ t, (p t).toReal * expect (σs'.recvLaw θ t) R ≤ (p t).toReal * Y θ t := by
    intro θ t
    by_cases hpt : p t = 0
    · simp [hpt]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    unfold SenderStrategy.recvLaw
    rw [expect_bind _ _ hR]
    refine expect_mono _ ⟨B, fun σ0 => abs_expect_le _ hRb⟩
      ⟨B, fun σ0 => abs_expect_le _ fun s => Gv_bound H θ t (σ0, s)⟩ fun σ0 _ => ?_
    rw [expect_bind _ _ hR]
    refine expect_mono _ ⟨B, fun s => abs_expect_le _ hRb⟩
      ⟨B, fun s => Gv_bound H θ t (σ0, s)⟩ fun s hs => ?_
    have hθS : θ ∈ St [(σ0, s)] := mem_St.2 (by simpa using hs)
    exact (eopt_theta H (List.cons_ne_nil _ _) hpt (by simp) hθS σs').trans_eq
      (value_head H hs hpt)
  have hYt : ∀ θ t, Y θ t = if t = 0 then Y θ 0 else Y θ 1 := by
    intro θ t
    split_ifs with ht
    · subst ht; rfl
    · simp only [hY, Gv_succ θ ht]
  -- the per-experiment bound
  have hσ0 : ∀ σ0 : Experiment Θ,
      ∑ θ, E.π0 θ * expect (σ0 θ) (fun s => Fmix E p σE lx cc θ (σ0, s)) ≤ E.Vbar := by
    intro σ0
    have hπ := prior_simplex E
    have hsw : ∑ θ, E.π0 θ * expect (σ0 θ) (fun s => Fmix E p σE lx cc θ (σ0, s)) =
        ∑' s, ∑ θ, E.π0 θ * (σ0 θ s).toReal * Fmix E p σE lx cc θ (σ0, s) := by
      have hsm : ∀ θ, Summable fun s => E.π0 θ * (σ0 θ s).toReal * Fmix E p σE lx cc θ (σ0, s) :=
        fun θ => ((summable_mul (σ0 θ) ⟨B, fun s => Fmix_bound H θ (σ0, s)⟩).mul_left
          (E.π0 θ)).congr fun s => by ring
      rw [Summable.tsum_finsetSum fun θ _ => hsm θ]
      unfold expect
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← tsum_mul_left]
      congr 1; funext s; ring
    rw [hsw]
    refine le_trans ?_ (cavU_jensen E hπ σ0)
    refine Summable.tsum_le_tsum (fun s => headmix_le H hv (σ0, s)) ?_ ?_
    · exact summable_sum fun θ _ => by
        have := (summable_mul (σ0 θ) ⟨B, fun s => Fmix_bound H θ (σ0, s)⟩).mul_left (E.π0 θ)
        refine this.congr fun s => ?_
        ring
    · refine Summable.of_norm_bounded ((summable_probOut E.π0 σ0).mul_right B) fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hπ _ s)]
      by_cases hP : probOut E.π0 σ0 s = 0
      · simp [hP]
      · exact mul_le_mul_of_nonneg_left (abs_cavU_le' E (postOf_simplex hπ hP))
          (probOut_nonneg hπ _ s)
  -- assemble
  have hsum : ∀ θ, Summable fun t => (p t).toReal * expect (σs'.recvLaw θ t) R := fun θ =>
    summable_mul p ⟨B, fun t => abs_expect_le _ hRb⟩
  have hsumY : ∀ θ, Summable fun t => (p t).toReal * Y θ t := fun θ =>
    summable_mul p ⟨B, hYb θ⟩
  unfold senderPayoff
  calc ∑ θ, E.π0 θ * ∑' t, (p t).toReal * expect (σs'.recvLaw θ t) R
      ≤ ∑ θ, E.π0 θ * ∑' t, (p t).toReal * Y θ t :=
        Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
          ((hsum θ).tsum_le_tsum (hstep θ) (hsumY θ)) ((prior_simplex E).1 θ)
    _ = ∑ θ, E.π0 θ * ((p 0).toReal * Y θ 0 + (1 - (p 0).toReal) * Y θ 1) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [← tsum_ite0]
        congr 1; congr 1; funext t; rw [hYt θ t]
    _ = ∑ θ, E.π0 θ * expect σs'.init
          (fun σ0 => expect (σ0 θ) (fun s => Fmix E p σE lx cc θ (σ0, s))) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        congr 1
        simp only [hY]
        rw [← expect_lin _ ⟨B, fun σ0 => abs_expect_le _ fun s => Gv_bound H θ 0 (σ0, s)⟩
          ⟨B, fun σ0 => abs_expect_le _ fun s => Gv_bound H θ 1 (σ0, s)⟩]
        congr 1; funext σ0
        rw [← expect_lin _ ⟨B, fun s => Gv_bound H θ 0 (σ0, s)⟩ ⟨B, fun s => Gv_bound H θ 1 (σ0, s)⟩]
        congr 1; funext s
        exact Gv_mix θ (σ0, s)
    _ = expect σs'.init (fun σ0 =>
          ∑ θ, E.π0 θ * expect (σ0 θ) (fun s => Fmix E p σE lx cc θ (σ0, s))) := by
        rw [expect_finsum]
        · refine Finset.sum_congr rfl fun θ _ => ?_
          rw [expect_smul]
        · intro θ
          refine ⟨|E.π0 θ| * B, fun σ0 => ?_⟩
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_expect_le _ fun s => Fmix_bound H θ (σ0, s))
            (abs_nonneg _)
    _ ≤ E.Vbar := by
        refine expect_le_of_support _ ⟨∑ θ, |E.π0 θ| * B, fun σ0 => ?_⟩ fun σ0 _ => hσ0 σ0
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_expect_le _ fun s => Fmix_bound H θ (σ0, s))
          (abs_nonneg _)

end Unb

end SelectiveDisclosure


/-! Realizing the unique optimal experiment, its credibility, and the equilibrium payoff. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


open MeasureTheory

namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]

section Real

variable (E : Environment Θ A) {σstar : ProbabilityMeasure (Belief Θ)}
  (hA2 : E.IsUniqueOptimal σstar)

/-- the experiment realizing the unique optimal split -/
noncomputable def σR : Experiment Θ :=
  realX E (prior_simplex E) σstar (show IsSplitOf E.π0 σstar from hA2.1.1)

theorem σR_value :
    ∑' s, probOut E.π0 (σR E hA2) s * E.uBar (postOf E.π0 (σR E hA2) s) = E.Vbar := by
  have hμ := prior_simplex E
  have hσ : IsSplitOf E.π0 σstar := hA2.1.1
  refine le_antisymm ?_ ?_
  · refine le_trans ?_ (cavU_jensen E hμ (σR E hA2))
    refine Summable.tsum_le_tsum (fun s => ?_) ?_ ?_
    · by_cases hP : probOut E.π0 (σR E hA2) s = 0
      · simp [hP]
      · exact mul_le_mul_of_nonneg_left (uBar_le_cavU E (postOf_simplex hμ hP))
          (probOut_nonneg hμ _ s)
    · refine Summable.of_norm_bounded ((summable_probOut E.π0 (σR E hA2)).mul_right (usBound E))
        fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hμ _ s)]
      exact mul_le_mul_of_nonneg_left (abs_uBar_le E _) (probOut_nonneg hμ _ s)
    · refine Summable.of_norm_bounded ((summable_probOut E.π0 (σR E hA2)).mul_right (usBound E))
        fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hμ _ s)]
      by_cases hP : probOut E.π0 (σR E hA2) s = 0
      · simp [hP]
      · exact mul_le_mul_of_nonneg_left (abs_cavU_le' E (postOf_simplex hμ hP))
          (probOut_nonneg hμ _ s)
  · unfold σR
    rw [value_realX, ← hA2.1.2]
    have h := decomp_ge E σstar
    unfold decomp at h
    rw [expUBar_ofPMF, expect_map _ _ ⟨usBound E, fun π => abs_uBar_le E _⟩, expect_fintype] at h
    exact h

include hA2 in
theorem decomp_eq : decomp E σstar = σstar := by
  have hbp := decomp_bp E σstar hA2.1.1
  have hge := decomp_ge E σstar
  have hle := le_Vbar E (decomp E σstar) hbp
  rw [hA2.1.2] at hge
  exact hA2.2 _ ⟨hbp, le_antisymm hle hge⟩

theorem stronglyCredible_zero : E.StronglyCredible (fun _ => 0) := by
  intro π' hπ' hsupp
  exfalso
  obtain ⟨θ, hθ⟩ : ∃ θ, 0 < π' θ := by
    by_contra hc; push_neg at hc
    have : ∑ θ, π' θ ≤ 0 := Finset.sum_nonpos fun θ _ => hc θ
    rw [hπ'.2] at this; linarith
  exact lt_irrefl _ (hsupp θ hθ)

theorem σR_credible (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (s : ℕ) : E.StronglyCredible (postOf E.π0 (σR E hA2) s) := by
  have hμ := prior_simplex E
  have hσ : IsSplitOf E.π0 σstar := hA2.1.1
  by_cases hP : probOut E.π0 (σR E hA2) s = 0
  · have : postOf E.π0 (σR E hA2) s = fun _ => 0 := by
      funext θ
      show _ / probOut E.π0 (σR E hA2) s = 0
      rw [hP, div_zero]
    rw [this]; exact stronglyCredible_zero E
  obtain ⟨a, rfl⟩ : s ∈ Set.range (encA (A := A)) := by
    by_contra hc
    exact hP (Finset.sum_eq_zero fun θ _ => realX_mul_out E hμ σstar hσ θ s hc)
  have hm : mass E σstar a ≠ 0 := by
    intro h0; apply hP; unfold σR; rw [probOut_realX, h0]; rfl
  unfold σR
  rw [postOf_realX E hμ σstar hσ a hm]
  have hI : Induces σstar (baryB E σstar a) := by
    have hd := decomp_eq E hA2
    suffices h : Induces (decomp E σstar) (baryB E σstar a) by rwa [hd] at h
    unfold decomp Induces ofPMF
    simp only [ProbabilityMeasure.coe_mk]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [← PMF.mem_support_iff, PMF.support_map]
    exact ⟨a, (PMF.mem_support_iff _ _).2 hm, rfl⟩
  exact hSC0 _ hI

end Real

section Payoff

variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}

theorem R_on_post (s : ℕ) (hP : probOut E.π0 σE s ≠ 0) :
    recvValue E (αU E p σE lx cc) [(σE, s)] = E.uBar (postOf E.π0 σE s) := by
  obtain ⟨θ0, hθ0⟩ : ∃ θ, E.π0 θ * (σE θ s).toReal ≠ 0 := by
    by_contra hc; push_neg at hc; exact hP (Finset.sum_eq_zero fun θ _ => hc θ)
  have hθS : θ0 ∈ St [(σE, s)] := mem_St.2 (by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy
    intro h0; apply hθ0; simp [h0])
  obtain ⟨t, hpt⟩ := exists_pos_type p
  have hne : (recvInfo p [(σE, s)]).Nonempty := by
    have := recv_nonempty_of p hpt (List.cons_ne_nil _ _) (by simp) hθS ∅
    rwa [disclosed_single'] at this
  rw [R_on_head E p σE lx cc rfl hne, naiveBelief_single]

/-- the equilibrium payoff is the value of the initial experiment -/
theorem payoff_eq :
    senderPayoff E p (GU E σE lx cc) (αU E p σE lx cc) =
      ∑' s, probOut E.π0 σE s * E.uBar (postOf E.π0 σE s) := by
  unfold senderPayoff
  set R := recvValue E (αU E p σE lx cc) with hRdef
  have hR : Bdd R := bdd_recvValue E _
  have hRb : ∀ h, |R h| ≤ usBound E := fun h => abs_recvValue_le E _ h
  have hlaw : ∀ θ t, expect ((GU E σE lx cc).recvLaw θ t) R =
      expect (σE θ) (fun s => R [(σE, s)]) := by
    intro θ t
    unfold SenderStrategy.recvLaw
    rw [show (GU E σE lx cc).init = PMF.pure σE from rfl, PMF.pure_bind, expect_bind _ _ hR]
    congr 1; funext s
    exact value_on_head (E := E) (p := p) (σE := σE) (lx := lx) (cc := cc)
      (x := (σE, s)) rfl θ t
  simp_rw [hlaw]
  simp_rw [tsum_mul_right, pmf_tsum_toReal, one_mul]
  have hsm : ∀ θ, Summable fun s => E.π0 θ * (σE θ s).toReal * R [(σE, s)] :=
    fun θ => ((summable_mul (σE θ) ⟨_, fun s => hRb [(σE, s)]⟩).mul_left (E.π0 θ)).congr
      fun s => by ring
  have hsw : ∑ θ, E.π0 θ * expect (σE θ) (fun s => R [(σE, s)]) =
      ∑' s, ∑ θ, E.π0 θ * (σE θ s).toReal * R [(σE, s)] := by
    rw [Summable.tsum_finsetSum fun θ _ => hsm θ]
    unfold expect
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← tsum_mul_left]
    congr 1; funext s; ring
  rw [hsw]
  congr 1; funext s
  rw [← Finset.sum_mul]
  change probOut E.π0 σE s * _ = _
  by_cases hP : probOut E.π0 σE s = 0
  · rw [hP, zero_mul, zero_mul]
  · rw [hRdef, R_on_post s hP]

end Payoff

end Unb

end SelectiveDisclosure


/-! The off-path heads: the receiver's mixed reply and the sender's concealment probabilities from
the continuation fixed point. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


open MeasureTheory

namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]

section FP

variable (E : Environment Θ A) (p : PMF ℕ)

open Classical in
/-- the receiver's belief at the head `x'` as a function of the concealment probabilities -/
noncomputable def betaSel (x' : Experiment Θ × ℕ) (c : Θ → ℝ) : Θ → ℝ :=
  if hr : Revealed [x'] then Pi.single (Classical.choose hr) 1 else betaH E (p 0).toReal x' c

theorem naiveLik_nonneg (x' : Experiment Θ × ℕ) (θ : Θ) : 0 ≤ naiveLik E [x'] θ := by
  rw [naiveLik_single]
  exact mul_nonneg ((prior_simplex E).1 θ) ENNReal.toReal_nonneg

theorem betaH_cont (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) :
    Continuous (fun c => betaH E (p 0).toReal x' c) := by
  set p0 := (p 0).toReal with hp0def
  have hp0pos : 0 < p0 := ENNReal.toReal_pos hp0 (PMF.apply_ne_top p 0)
  have hp01 : p0 ≤ 1 := p0_le_one p
  have hcl : ∀ θ, Continuous fun c : Θ → ℝ => max 0 (min 1 (c θ)) := fun θ =>
    continuous_const.max (continuous_const.min (continuous_apply θ))
  have hcl0 : ∀ (c : Θ → ℝ) θ, 0 ≤ max 0 (min 1 (c θ)) := fun c θ => le_max_left _ _
  by_cases hS : ∑ θ, naiveLik E [x'] θ = 0
  · have hz : ∀ θ, naiveLik E [x'] θ = 0 := fun θ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => naiveLik_nonneg E x' θ).1 hS θ
        (Finset.mem_univ θ)
    have : (fun c => betaH E p0 x' c) = fun _ => fun _ => 0 := by
      funext c θ; simp [betaH, hz]
    rw [this]; exact continuous_const
  have hSpos : 0 < ∑ θ, naiveLik E [x'] θ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun θ _ => naiveLik_nonneg E x' θ) (Ne.symm hS)
  refine continuous_pi fun θ => ?_
  unfold betaH
  refine Continuous.div ?_ ?_ fun c => ?_
  · exact continuous_const.mul (continuous_const.add (continuous_const.mul (hcl θ)))
  · exact continuous_finset_sum _ fun θ' _ =>
      continuous_const.mul (continuous_const.add (continuous_const.mul (hcl θ')))
  · refine ne_of_gt (lt_of_lt_of_le (mul_pos hSpos hp0pos) ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun θ' _ => mul_le_mul_of_nonneg_left ?_ (naiveLik_nonneg E x' θ')
    have := hcl0 c θ'
    nlinarith

theorem betaSel_cont (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) : Continuous (betaSel E p x') := by
  unfold betaSel
  split_ifs
  · exact continuous_const
  · exact betaH_cont E p hp0 x'

theorem fp_exists (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧ (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧
      (∀ a, l a ≠ 0 → a ∈ E.Astar (betaSel E p x' c)) ∧
      (∀ θ, E.uState θ < ∑ a, l a * E.us a → c θ = 1) ∧
      (∀ θ, ∑ a, l a * E.us a < E.uState θ → c θ = 0) :=
  continuation_fixed_point E (betaSel E p x') (betaSel_cont E p hp0 x') E.uState

variable {p}

/-- the receiver's mixed reply at the head `x'` (as weights) -/
noncomputable def lF (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) : A → ℝ :=
  Classical.choose (fp_exists E p hp0 x')

/-- the sender's concealment probabilities after the head `x'` -/
noncomputable def cF (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) : Θ → ℝ :=
  Classical.choose (Classical.choose_spec (fp_exists E p hp0 x'))

theorem F_spec (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) :
    (∀ a, 0 ≤ lF E hp0 x' a) ∧ ∑ a, lF E hp0 x' a = 1 ∧ (∀ θ, 0 ≤ cF E hp0 x' θ ∧ cF E hp0 x' θ ≤ 1) ∧
      (∀ a, lF E hp0 x' a ≠ 0 → a ∈ E.Astar (betaSel E p x' (cF E hp0 x'))) ∧
      (∀ θ, E.uState θ < ∑ a, lF E hp0 x' a * E.us a → cF E hp0 x' θ = 1) ∧
      (∀ θ, ∑ a, lF E hp0 x' a * E.us a < E.uState θ → cF E hp0 x' θ = 0) :=
  Classical.choose_spec (Classical.choose_spec (fp_exists E p hp0 x'))

theorem lF_sum (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) :
    ∑ a, ENNReal.ofReal (lF E hp0 x' a) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (F_spec E hp0 x').1 a), (F_spec E hp0 x').2.1,
    ENNReal.ofReal_one]

/-- the receiver's mixed reply at the head `x'` -/
noncomputable def lxF (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (lF E hp0 x' a)) (lF_sum E hp0 x')

theorem lxF_toReal (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) (a : A) :
    (lxF E hp0 x' a).toReal = lF E hp0 x' a := by
  simp [lxF, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((F_spec E hp0 x').1 a)]

theorem v0L_F (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) :
    v0L E (lxF E hp0) x' = ∑ a, lF E hp0 x' a * E.us a := by
  unfold v0L; simp_rw [lxF_toReal]

theorem lxF_ne (hp0 : p 0 ≠ 0) {x' : Experiment Θ × ℕ} {a : A} (h : lxF E hp0 x' a ≠ 0) :
    lF E hp0 x' a ≠ 0 := by
  intro h0; apply h; simp [lxF, PMF.ofFintype_apply, h0]

theorem uLow_le_us' {π : Θ → ℝ} {a : A} (ha : a ∈ E.Astar π) : E.uLow π ≤ E.us a :=
  csInf_le ((Set.toFinite _).image _).bddBelow ⟨a, ha, rfl⟩

theorem mix_le_uBar {l : A → ℝ} (hl0 : ∀ a, 0 ≤ l a) (hl1 : ∑ a, l a = 1) {π : Θ → ℝ}
    (hA : ∀ a, l a ≠ 0 → a ∈ E.Astar π) : ∑ a, l a * E.us a ≤ E.uBar π := by
  calc ∑ a, l a * E.us a ≤ ∑ a, l a * E.uBar π := Finset.sum_le_sum fun a _ => by
        by_cases h : l a = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (us_le_uBar E (hA a h)) (hl0 a)
    _ = E.uBar π := by rw [← Finset.sum_mul, hl1, one_mul]

theorem betaSel_rev (x' : Experiment Θ × ℕ) {θ : Θ} (hθ : St [x'] = {θ}) (c : Θ → ℝ) :
    betaSel E p x' c = Pi.single θ 1 := by
  have hr : Revealed [x'] := ⟨θ, hθ⟩
  unfold betaSel
  rw [dif_pos hr]
  have h1 : St [x'] = {Classical.choose hr} := Classical.choose_spec hr
  have h2 : Classical.choose hr = θ := Finset.singleton_inj.1 (h1.symm.trans hθ)
  rw [h2]

theorem betaSel_nr (x' : Experiment Θ × ℕ) (hr : ¬ Revealed [x']) (c : Θ → ℝ) :
    betaSel E p x' c = betaH E (p 0).toReal x' c := by
  unfold betaSel; rw [dif_neg hr]

end FP

end Unb

end SelectiveDisclosure


/-! **Existence of a PEBE attaining `V̄`** when `p(0) > 0` and the type distribution has unbounded
support. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


open MeasureTheory

namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]

section Main

variable {E : Environment Θ A} {p : PMF ℕ} {σstar : ProbabilityMeasure (Belief Θ)}

theorem hyp_F (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hp0 : p 0 ≠ 0) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0) :
    Hyp E p (σR E hA2) (lxF E hp0) (cF E hp0) where
  hA1 := hA1
  hunb := hunb
  hc := fun x' => (F_spec E hp0 x').2.2.1
  hfp1 := fun x' θ hx h => (F_spec E hp0 x').2.2.2.2.1 θ (by rwa [v0L_F] at h)
  hfp0 := fun x' θ hx h => (F_spec E hp0 x').2.2.2.2.2 θ (by rwa [v0L_F] at h)
  hv0rev := fun x' θ hx hθ => by
    rw [v0L_F]
    have hA := (F_spec E hp0 x').2.2.2.1
    rw [betaSel_rev E (p := p) x' hθ] at hA
    have hus : ∀ a, lF E hp0 x' a ≠ 0 → E.us a = E.uState θ := fun a ha =>
      le_antisymm (us_le_uBar E (hA a ha))
        (by rw [← uLow_single E hA1 θ]; exact uLow_le_us' E (hA a ha))
    calc ∑ a, lF E hp0 x' a * E.us a = ∑ a, lF E hp0 x' a * E.uState θ :=
          Finset.sum_congr rfl fun a _ => by
            by_cases h : lF E hp0 x' a = 0
            · simp [h]
            · rw [hus a h]
      _ = E.uState θ := by rw [← Finset.sum_mul, (F_spec E hp0 x').2.1, one_mul]
  hSC := fun x hx hS => by
    rw [naiveBelief_single, hx]
    exact σR_credible E hA2 hSC0 x.2

theorem hv_F (hA2 : E.IsUniqueOptimal σstar) (hp0 : p 0 ≠ 0) :
    ∀ x' : Experiment Θ × ℕ, x'.1 ≠ σR E hA2 → ¬ Revealed [x'] →
      v0L E (lxF E hp0) x' ≤ E.uBar (betaH E (p 0).toReal x' (cF E hp0 x')) := by
  intro x' hx hr
  rw [v0L_F]
  have hA := (F_spec E hp0 x').2.2.2.1
  rw [betaSel_nr E (p := p) x' hr] at hA
  exact mix_le_uBar E (F_spec E hp0 x').1 (F_spec E hp0 x').2.1 hA

theorem recv_F (hA2 : E.IsUniqueOptimal σstar) (hp0 : p 0 ≠ 0) (h : Hist Θ)
    (hne : (recvInfo p h).Nonempty) (a : A)
    (ha : αU E p (σR E hA2) (lxF E hp0) (cF E hp0) h a ≠ 0) :
    a ∈ E.Astar (recvBelief (νU E p (σR E hA2) (lxF E hp0) (cF E hp0)) p h) := by
  refine alphaU_opt E (v0L E (lxF E hp0)) (σR E hA2) (lxF E hp0) _ h ?_ a ha
  rintro x rfl hx a' ha'
  have hA := (F_spec E hp0 x).2.2.2.1 a' (lxF_ne E hp0 ha')
  by_cases hr : Revealed [x]
  · obtain ⟨θ, hθ⟩ := hr
    rw [betaSel_rev E (p := p) x hθ] at hA
    have hμ := simplex_single (hθ ▸ suppIn_recv E p (σR E hA2) (lxF E hp0) (cF E hp0) hne)
    rw [hμ]; exact hA
  · rw [betaSel_nr E (p := p) x hr] at hA
    have : recvBelief (νU E p (σR E hA2) (lxF E hp0) (cF E hp0)) p [x] =
        betaH E (p 0).toReal x (cF E hp0 x) := funext fun θ =>
      recvBelief_head E (v0L E (lxF E hp0)) (σR E hA2) (cF E hp0) p hp0 hx hr
        ((F_spec E hp0 x).2.2.1) hne θ
    rw [this]; exact hA

/-- **A PEBE attaining the commitment value** (unbounded support, `p(0) > 0`). -/
theorem pebe_unb (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hp0 : p 0 ≠ 0) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar := by
  have H := hyp_F hA1 hA2 hSC0 hp0 hunb
  have hcps := νU_cps E p (σR E hA2) (lxF E hp0) (cF E hp0)
  have hpay : senderPayoff E p (GU E (σR E hA2) (lxF E hp0) (cF E hp0))
      (αU E p (σR E hA2) (lxF E hp0) (cF E hp0)) = E.Vbar := by
    rw [payoff_eq]; exact σR_value E hA2
  refine ⟨GU E (σR E hA2) (lxF E hp0) (cF E hp0), αU E p (σR E hA2) (lxF E hp0) (cF E hp0),
    νU E p (σR E hA2) (lxF E hp0) (cF E hp0), ⟨hcps, ?_, recv_F hA2 hp0, ?_, ?_, ?_⟩, hpay⟩
  · exact genLex_isInduced E p _ (rank Θ) (sigU_wf E _ _ _)
  · intro σs'; rw [hpay]; exact payoff_le H (hv_F hA2 hp0) σs'
  · intro t h hne hS σs'; exact exp_cond H hcps t h hne hS σs'
  · intro t hs hS σs'; exact disc_cond H hcps t hs hS σs'

end Main

end Unb

end SelectiveDisclosure


/-! The receiver's belief at an off-path head set when some type `t ≥ 1` conceals with positive
probability (no assumption on `p 0`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)

theorem recvBelief_head' (p : PMF ℕ) {x' : Experiment Θ × ℕ} {t1 : ℕ} (ht1 : p t1 ≠ 0)
    (ht1p : 1 ≤ t1) {θ1 : Θ} (hθ1 : θ1 ∈ St [x']) (hcθ1 : 0 < cc x' θ1) (hx : x'.1 ≠ σE)
    (hnr : ¬ Revealed [x']) (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
    (hne : (recvInfo p [x']).Nonempty) (θ : Θ) :
    recvBelief (genLex E p (sigU E v0 σE cc) (rank Θ)).nu p [x'] θ =
      betaH E (p 0).toReal x' (cc x') θ := by
  set G := sigU E v0 σE cc
  set W : Θ → ENNReal := fun θ => lik θ [x'] * (p 0 + (1 - p 0) * ENNReal.ofReal (cc x' θ))
  rw [(genLex E p G (rank Θ)).recvBelief_eq E.prior [x'] (key 0 [(0, SAct.exp x'.1)]) ?hk ?hmin W
    (S_head E v0 σE cc p hx hnr hc) θ]
  case hk =>
    have hθ1' : x'.1 θ1 x'.2 ≠ 0 := mem_St.1 hθ1 x' (by simp)
    refine ⟨⟨θ1, t1, [x', (revE, code θ1)], ∅⟩, ⟨⟨ht1, by simp, by simp; omega, ?_, by simp⟩,
      by simp [disclosed]⟩, ?_⟩
    · intro z hz
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hθ1'
      · simp [revE, PMF.pure_apply]
    · show (rank Θ).κ' t1 (devsQ G t1 [x', (revE, code θ1)] ∅) = _
      rw [devsQ_main (E := E) (v0 := v0) hx hnr hθ1' t1 hcθ1 (hc θ1).2]
      exact (rank Θ).share t1 0 _ (by simp)
  case hmin =>
    intro P hP
    obtain ⟨l, hl⟩ := devs_head E v0 σE cc hx hP
    show (rank Θ).κ' 0 _ ≤ (rank Θ).κ' P.t (devs G P)
    rw [hl, (rank Θ).share 0 P.t _ (by simp)]
    rcases eq_or_ne l [] with h0 | h0
    · rw [h0, List.append_nil]
    · exact ((rank Θ).mono _ _ _ h0).le
  have hp1 : p 0 ≤ 1 := PMF.coe_le_one p 0
  have hfin : ∀ θ, E.prior θ * W θ ≠ ⊤ := by
    intro θ
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (lik_ne_top θ _) ?_)
    exact ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.mul_ne_top
      (ENNReal.sub_ne_top ENNReal.one_ne_top) ENNReal.ofReal_ne_top⟩
  have hreal : ∀ θ, (E.prior θ * W θ).toReal =
      naiveLik E [x'] θ * ((p 0).toReal + (1 - (p 0).toReal) * max 0 (min 1 (cc x' θ))) := by
    intro θ
    have hm : max 0 (min 1 (cc x' θ)) = cc x' θ := by
      rw [min_eq_right (hc θ).2, max_eq_right (hc θ).1]
    simp only [W, ENNReal.toReal_mul, lik_toReal, naiveLik, Environment.π0, hm]
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top
      (ENNReal.sub_ne_top ENNReal.one_ne_top) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hp1 ENNReal.one_ne_top, ENNReal.toReal_ofReal (hc θ).1,
      ENNReal.toReal_one]
    ring
  rw [ENNReal.toReal_div, ENNReal.toReal_sum (fun θ _ => hfin θ), betaH, hreal]
  simp only [hreal]

end Unb

end SelectiveDisclosure


/-! **Existence for `p(0) = 0`** (unbounded support): at an off-path head only the state with the
lowest full-information payoff conceals, and the receiver believes that state. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


open MeasureTheory

namespace SelectiveDisclosure

namespace Unb

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]

section Skeptic

variable (E : Environment Θ A)

/-- the consistent state with the lowest full-information payoff -/
noncomputable def thMin (x' : Experiment Θ × ℕ) (h : (St [x']).Nonempty) : Θ :=
  Classical.choose (Finset.exists_min_image (St [x']) E.uState h)

theorem thMin_spec (x' : Experiment Θ × ℕ) (h : (St [x']).Nonempty) :
    thMin E x' h ∈ St [x'] ∧ ∀ θ ∈ St [x'], E.uState (thMin E x' h) ≤ E.uState θ :=
  Classical.choose_spec (Finset.exists_min_image (St [x']) E.uState h)

open Classical in
/-- the receiver's reply at the head `x'`: a best reply to the worst consistent state -/
noncomputable def lS (x' : Experiment Θ × ℕ) : PMF A :=
  if h : (St [x']).Nonempty then PMF.pure (bestU E (Pi.single (thMin E x' h) 1))
  else PMF.pure (Classical.arbitrary A)

theorem v0L_pure (lx : Experiment Θ × ℕ → PMF A) (x' : Experiment Θ × ℕ) (a : A)
    (h : lx x' = PMF.pure a) : v0L E lx x' = E.us a := by
  unfold v0L
  rw [h, Finset.sum_eq_single a (fun b _ hb => by simp [PMF.pure_apply, hb]) (by simp)]
  simp

theorem v0L_lS {x' : Experiment Θ × ℕ} (h : (St [x']).Nonempty) :
    v0L E (lS E) x' = E.uState (thMin E x' h) := by
  rw [v0L_pure E _ x' (bestU E (Pi.single (thMin E x' h) 1)) (by simp [lS, dif_pos h]), us_bestU]
  rfl

open Classical in
/-- concealment: the states strictly below the value, and the worst consistent state -/
noncomputable def cS (x' : Experiment Θ × ℕ) (θ : Θ) : ℝ :=
  if E.uState θ < v0L E (lS E) x' ∨ (∃ h : (St [x']).Nonempty, θ = thMin E x' h) then 1 else 0

theorem cS_thMin {x' : Experiment Θ × ℕ} (h : (St [x']).Nonempty) : cS E x' (thMin E x' h) = 1 := by
  unfold cS; rw [if_pos (Or.inr ⟨h, rfl⟩)]

theorem cS_zero {x' : Experiment Θ × ℕ} (h : (St [x']).Nonempty) {θ : Θ} (hθ : θ ∈ St [x'])
    (hne : θ ≠ thMin E x' h) : cS E x' θ = 0 := by
  unfold cS
  rw [if_neg]
  rintro (hl | ⟨h', rfl⟩)
  · rw [v0L_lS E h] at hl
    exact absurd ((thMin_spec E x' h).2 θ hθ) (not_le.2 hl)
  · exact hne rfl

theorem naiveLik_zero {x' : Experiment Θ × ℕ} {θ : Θ} (hθ : θ ∉ St [x']) : naiveLik E [x'] θ = 0 := by
  rw [naiveLik_single]
  have : x'.1 θ x'.2 = 0 := by
    by_contra hc; exact hθ (mem_St.2 (by simpa using hc))
  simp [this]

theorem naiveLik_pos {x' : Experiment Θ × ℕ} {θ : Θ} (hθ : θ ∈ St [x']) : 0 < naiveLik E [x'] θ := by
  rw [naiveLik_single]
  refine mul_pos (ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _))
    (ENNReal.toReal_pos (mem_St.1 hθ x' (by simp)) (PMF.apply_ne_top _ _))

theorem betaH_cS {p0 : ℝ} (hp0 : p0 = 0) {x' : Experiment Θ × ℕ} (h : (St [x']).Nonempty) :
    betaH E p0 x' (cS E x') = Pi.single (thMin E x' h) 1 := by
  subst hp0
  have hcl : ∀ θ, max 0 (min 1 (cS E x' θ)) = cS E x' θ := fun θ => by
    unfold cS; split_ifs <;> norm_num
  have hterm : ∀ θ, naiveLik E [x'] θ * (0 + (1 - 0) * max 0 (min 1 (cS E x' θ))) =
      if θ = thMin E x' h then naiveLik E [x'] θ else 0 := by
    intro θ
    rw [hcl]
    by_cases h1 : θ = thMin E x' h
    · subst h1; rw [cS_thMin, if_pos rfl]; ring
    · rw [if_neg h1]
      by_cases hS : θ ∈ St [x']
      · rw [cS_zero E h hS h1]; ring
      · rw [naiveLik_zero E hS]; ring
  funext θ
  unfold betaH
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (thMin E x' h), if_pos (Finset.mem_univ _)]
  by_cases h1 : θ = thMin E x' h
  · subst h1
    rw [if_pos rfl, Pi.single_eq_same, div_self (naiveLik_pos E (thMin_spec E x' h).1).ne']
  · rw [if_neg h1, Pi.single_eq_of_ne h1, zero_div]

end Skeptic

section Main0

variable {E : Environment Θ A} {p : PMF ℕ} {σstar : ProbabilityMeasure (Belief Θ)}

theorem hyp_S (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0) :
    Hyp E p (σR E hA2) (lS E) (cS E) where
  hA1 := hA1
  hunb := hunb
  hc := fun x' θ => by unfold cS; split_ifs <;> norm_num
  hfp1 := fun x' θ hx h => by unfold cS; rw [if_pos (Or.inl h)]
  hfp0 := fun x' θ hx h => by
    unfold cS
    rw [if_neg]
    rintro (hl | ⟨h', rfl⟩)
    · exact lt_asymm h hl
    · rw [v0L_lS E h'] at h; exact lt_irrefl _ h
  hv0rev := fun x' θ hx hθ => by
    have h : (St [x']).Nonempty := ⟨θ, by rw [hθ]; simp⟩
    rw [v0L_lS E h]
    have := (thMin_spec E x' h).1
    rw [hθ, Finset.mem_singleton] at this
    rw [this]
  hSC := fun x hx hS => by
    rw [naiveBelief_single, hx]
    exact σR_credible E hA2 hSC0 x.2

theorem astar_zero (a : A) : a ∈ E.Astar (fun _ : Θ => (0 : ℝ)) := by
  intro a'; simp [Environment.recvPayoff]

theorem hv_S (hA2 : E.IsUniqueOptimal σstar) (hp0 : p 0 = 0) :
    ∀ x' : Experiment Θ × ℕ, x'.1 ≠ σR E hA2 → ¬ Revealed [x'] →
      v0L E (lS E) x' ≤ E.uBar (betaH E (p 0).toReal x' (cS E x')) := by
  intro x' hx hr
  by_cases h : (St [x']).Nonempty
  · rw [betaH_cS E (by simp [hp0]) h, v0L_lS E h]; rfl
  · have hz : betaH E (p 0).toReal x' (cS E x') = fun _ => 0 := by
      funext θ
      unfold betaH
      rw [naiveLik_zero E (fun hθ => h ⟨θ, hθ⟩), zero_mul, zero_div]
    rw [hz, v0L_pure E _ x' (Classical.arbitrary A) (by simp [lS, dif_neg h])]
    exact us_le_uBar E (astar_zero _)

theorem recv_S (hA2 : E.IsUniqueOptimal σstar) (hp0 : p 0 = 0)
    (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0) (h : Hist Θ)
    (hne : (recvInfo p h).Nonempty) (a : A)
    (ha : αU E p (σR E hA2) (lS E) (cS E) h a ≠ 0) :
    a ∈ E.Astar (recvBelief (νU E p (σR E hA2) (lS E) (cS E)) p h) := by
  refine alphaU_opt E (v0L E (lS E)) (σR E hA2) (lS E) _ h ?_ a ha
  rintro x rfl hx a' ha'
  have hS : (St [x]).Nonempty := by
    obtain ⟨P, hP⟩ := hne
    refine ⟨P.θ, mem_St.2 fun y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    obtain ⟨z, r, hz⟩ : ∃ z r, P.hs = z :: r := by
      cases hh : P.hs with
      | nil => exact absurd hh hP.1.2.1
      | cons z r => exact ⟨z, r, rfl⟩
    have hd := hP.2
    rw [hz] at hd
    simp only [disclosed, List.cons.injEq] at hd
    exact hP.1.2.2.2.1 _ (by rw [hz, ← hd.1]; simp)
  have hA : a' ∈ E.Astar (Pi.single (thMin E x hS) 1) := by
    have : lS E x = PMF.pure (bestU E (Pi.single (thMin E x hS) 1)) := by simp [lS, dif_pos hS]
    rw [this] at ha'
    rw [pure_ne ha']; exact bestU_mem E _
  by_cases hr : Revealed [x]
  · obtain ⟨θ, hθ⟩ := hr
    have hμ := simplex_single (hθ ▸ suppIn_recv E p (σR E hA2) (lS E) (cS E) hne)
    have ht := (thMin_spec E x hS).1
    rw [hθ, Finset.mem_singleton] at ht
    rw [hμ, ← ht]; exact hA
  · obtain ⟨t1, ht1, hpt1⟩ := hunb 1
    have hb := fun θ => recvBelief_head' E (v0L E (lS E)) (σR E hA2) (cS E) p hpt1 ht1
      (thMin_spec E x hS).1 (by rw [cS_thMin]; norm_num) hx hr
      (fun θ => by unfold cS; split_ifs <;> norm_num) hne θ
    have : recvBelief (νU E p (σR E hA2) (lS E) (cS E)) p [x] = Pi.single (thMin E x hS) 1 := by
      funext θ; rw [hb θ, betaH_cS E (by simp [hp0]) hS]
    rw [this]; exact hA

/-- **A PEBE attaining the commitment value** (unbounded support, `p(0) = 0`). -/
theorem pebe_unb0 (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hp0 : p 0 = 0) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar := by
  have H := hyp_S hA1 hA2 hSC0 hunb
  have hcps := νU_cps E p (σR E hA2) (lS E) (cS E)
  have hpay : senderPayoff E p (GU E (σR E hA2) (lS E) (cS E))
      (αU E p (σR E hA2) (lS E) (cS E)) = E.Vbar := by
    rw [payoff_eq]; exact σR_value E hA2
  refine ⟨GU E (σR E hA2) (lS E) (cS E), αU E p (σR E hA2) (lS E) (cS E),
    νU E p (σR E hA2) (lS E) (cS E), ⟨hcps, ?_, recv_S hA2 hp0 hunb, ?_, ?_, ?_⟩, hpay⟩
  · exact genLex_isInduced E p _ (rank Θ) (sigU_wf E _ _ _)
  · intro σs'; rw [hpay]; exact payoff_le H (hv_S hA2 hp0) σs'
  · intro t h hne hS σs'; exact exp_cond H hcps t h hne hS σs'
  · intro t hs hS σs'; exact disc_cond H hcps t hs hS σs'

/-- **A PEBE attaining the commitment value for every type distribution with unbounded
support.** -/
theorem pebe_unbounded (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar := by
  by_cases hp0 : p 0 = 0
  · exact pebe_unb0 hA1 hA2 hSC0 hp0 hunb
  · exact pebe_unb hA1 hA2 hSC0 hp0 hunb

end Main0

end Unb

end SelectiveDisclosure


/-! Bounded support: basic objects — the state ranking, the skeptical state of a history, the
recommendation experiment of a joint, the uninformative experiment and chains of recommendations. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)

open Classical in
/-- an injective ranking of the states, increasing in `u(θ)` -/
noncomputable def uRank (θ : Θ) : ℕ :=
  (Finset.univ.filter fun θ' => E.uState θ' < E.uState θ).card * Fintype.card Θ +
    (Fintype.equivFin Θ θ : ℕ)

theorem uRank_inj : Function.Injective (uRank E) := by
  intro a b h
  unfold uRank at h
  have ha : (Fintype.equivFin Θ a : ℕ) < Fintype.card Θ := (Fintype.equivFin Θ a).2
  have hb : (Fintype.equivFin Θ b : ℕ) < Fintype.card Θ := (Fintype.equivFin Θ b).2
  have hfin : (Fintype.equivFin Θ a : ℕ) = Fintype.equivFin Θ b := by
    have := congrArg (· % Fintype.card Θ) h
    simp only [Nat.mul_add_mod_of_lt ha, Nat.mul_add_mod_of_lt hb] at this
    exact this
  exact (Fintype.equivFin Θ).injective (Fin.ext hfin)

theorem uRank_lt {a b : Θ} (h : E.uState a < E.uState b) : uRank E a < uRank E b := by
  classical
  unfold uRank
  have hsub : (Finset.univ.filter fun θ' => E.uState θ' < E.uState a) ⊂
      (Finset.univ.filter fun θ' => E.uState θ' < E.uState b) := by
    refine Finset.ssubset_iff_of_subset (fun θ hθ => ?_) |>.2 ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢; linarith
    · simp [h]
    · simp
  have hc := Finset.card_lt_card hsub
  have ha : (Fintype.equivFin Θ a : ℕ) < Fintype.card Θ := (Fintype.equivFin Θ a).2
  have : (Finset.univ.filter fun θ' => E.uState θ' < E.uState a).card * Fintype.card Θ +
      Fintype.card Θ ≤ (Finset.univ.filter fun θ' => E.uState θ' < E.uState b).card *
      Fintype.card Θ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  omega

theorem uState_le_of_uRank_le {a b : Θ} (h : uRank E a ≤ uRank E b) : E.uState a ≤ E.uState b := by
  by_contra hc
  push_neg at hc
  have := uRank_lt E hc
  omega

open Classical in
/-- the skeptical state of a history: the consistent state of smallest rank -/
noncomputable def thG (h : Hist Θ) : Θ :=
  if hne : (St h).Nonempty then Classical.choose (Finset.exists_min_image (St h) (uRank E) hne)
  else E.prior.support_nonempty.choose

theorem thG_spec {h : Hist Θ} (hne : (St h).Nonempty) :
    thG E h ∈ St h ∧ ∀ θ ∈ St h, uRank E (thG E h) ≤ uRank E θ := by
  unfold thG; rw [dif_pos hne]
  exact Classical.choose_spec (Finset.exists_min_image (St h) (uRank E) hne)

theorem thG_le {h : Hist Θ} (hne : (St h).Nonempty) {θ : Θ} (hθ : θ ∈ St h) :
    E.uState (thG E h) ≤ E.uState θ :=
  uState_le_of_uRank_le E ((thG_spec E hne).2 θ hθ)

theorem thG_of_single {h : Hist Θ} {θ : Θ} (hS : St h = {θ}) : thG E h = θ := by
  have hne : (St h).Nonempty := by rw [hS]; simp
  have := (thG_spec E hne).1
  rw [hS] at this; simpa using this

/-- the rank used for revealing-deviation outcomes -/
noncomputable def rkO (s : ℕ) : ℕ := uRank E (decode E s)

/-! ### Recommendation experiments -/

/-- the outcome code of a recommendation (disjoint from the state codes) -/
noncomputable def ocode (Θ : Type u) [Fintype Θ] (o : Option A) : ℕ :=
  Fintype.card Θ + 3 + (Fintype.equivFin (Option A) o : ℕ)

theorem ocode_inj : Function.Injective (ocode (A := A) Θ) := by
  intro a b h
  unfold ocode at h
  exact (Fintype.equivFin (Option A)).injective (Fin.ext (by omega))

theorem code_lt_ocode (θ : Θ) (o : Option A) : code θ < ocode Θ o := by
  unfold code ocode
  have := (Fintype.equivFin Θ θ).2
  omega

open Classical in
/-- decode a recommendation -/
noncomputable def odecode (Θ : Type u) [Fintype Θ] (s : ℕ) : Option A :=
  if h : ∃ o, ocode Θ o = s then Classical.choose h else none

theorem odecode_ocode (o : Option A) : odecode Θ (ocode Θ o) = o := by
  unfold odecode
  have h : ∃ o', ocode Θ o' = ocode Θ o := ⟨o, rfl⟩
  rw [dif_pos h]
  exact ocode_inj (Classical.choose_spec h)

open Classical in
/-- a distribution from a weight vector (a point mass on `none` if the weights are not a
probability vector) -/
noncomputable def vecPMF (w : Option A → ℝ) : PMF (Option A) :=
  if h : (∀ o, 0 ≤ w o) ∧ ∑ o, w o = 1 then
    PMF.ofFintype (fun o => ENNReal.ofReal (w o)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => h.1 o), h.2, ENNReal.ofReal_one])
  else PMF.pure none

theorem vecPMF_apply {w : Option A → ℝ} (h : (∀ o, 0 ≤ w o) ∧ ∑ o, w o = 1) (o : Option A) :
    vecPMF w o = ENNReal.ofReal (w o) := by
  unfold vecPMF; rw [dif_pos h]; rfl

/-- the recommendation experiment of a joint `J` at the belief `b` -/
noncomputable def ejE (J : Θ → Option A → ℝ) (b : Θ → ℝ) : Experiment Θ :=
  fun θ => (vecPMF fun o => J θ o / b θ).map (ocode Θ)

/-- the uninformative experiment -/
noncomputable def unifE : Experiment Θ := fun _ => PMF.pure 0

include E in
theorem ejE_ne_revE (J : Θ → Option A → ℝ) (b : Θ → ℝ) : ejE J b ≠ (revE : Experiment Θ) := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  have h2 : revE θ (code θ) ≠ 0 := by simp [revE]
  rw [← h1] at h2
  unfold ejE at h2
  rw [PMF.map_apply] at h2
  obtain ⟨o, ho⟩ : ∃ o, (if code θ = ocode Θ o then
      (vecPMF fun o => J θ o / b θ) o else 0) ≠ 0 := by
    by_contra hc; push_neg at hc
    exact h2 (ENNReal.tsum_eq_zero.2 fun o => by convert hc o)
  split_ifs at ho with hc
  · exact absurd hc (Nat.ne_of_lt (code_lt_ocode θ o))
  · exact ho rfl

include E in
theorem unifE_ne_revE : (unifE : Experiment Θ) ≠ revE := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  have h2 : unifE θ 0 ≠ 0 := by simp [unifE]
  rw [h1] at h2
  have := revE_ne h2
  have := three_le_code θ
  omega

open Classical in
/-- the outcome of the last recommendation of a chain, read from the reversed history: unif
pairs are skipped, and the chain must end in the recommendation experiment of its prefix -/
noncomputable def chainR (ej : Hist Θ → Experiment Θ) : List (Experiment Θ × ℕ) → Option ℕ
  | [] => none
  | y :: rest =>
    if y = (unifE, 0) then chainR ej rest
    else if rest ≠ [] ∧ y.1 = ej rest.reverse then some y.2 else none

/-- the outcome of the last recommendation of a chain ending the history `h` -/
noncomputable def chainOut (ej : Hist Θ → Experiment Θ) (h : Hist Θ) : Option ℕ :=
  chainR ej h.reverse

theorem chainOut_snoc_unif (ej : Hist Θ → Experiment Θ) (h : Hist Θ) :
    chainOut ej (h ++ [(unifE, 0)]) = chainOut ej h := by
  unfold chainOut
  rw [List.reverse_append]
  simp [chainR]

theorem chainOut_snoc_ej (ej : Hist Θ → Experiment Θ) (h : Hist Θ) (hne : h ≠ []) (s : ℕ)
    (hs : (ej h, s) ≠ (unifE, 0)) :
    chainOut ej (h ++ [(ej h, s)]) = some s := by
  unfold chainOut
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, chainR]
  rw [if_neg hs, if_pos ⟨by simpa using hne, by simp⟩]

end Bnd

end SelectiveDisclosure


/-! Bounded support: the sender strategy. Types `1 ≤ t < N` reveal the state after an off-path
initial experiment (as in the unbounded construction); the largest type `N` runs the
recommendation experiment of an LP-optimal joint and then uninformative experiments, disclosing
everything after a recommended action and nothing after the recommendation to conceal. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- the recommendation experiment used at the history `h` -/
noncomputable def ejAt (h : Hist Θ) : Experiment Θ := ejE (Jf h) (naiveBelief E h)

/-- the designed value of an off-path receiver set (initial pair first) -/
noncomputable def RtB (h : Hist Θ) : ℝ :=
  if h.length = 1 then vOf v0 h
  else if h.length = N + 1 then E.uBar (naiveBelief E h)
  else E.uState (thG E h)

open Classical in
/-- the experimenting rule -/
noncomputable def nextB (t : ℕ) (h : Hist Θ) : PMF (Option (Experiment Θ)) :=
  if OffHead σE h then
    (if t = N then
      (if chainOut (ejAt E Jf) h ≠ none then PMF.pure (some unifE)
        else if Revealed h then PMF.pure none else PMF.pure (some (ejAt E Jf h)))
    else (if Revealed h then PMF.pure none else PMF.pure (some revE)))
  else PMF.pure none

/-- `hs` is the designated history of type `N` for the off-path set `x' :: g` (kind A) -/
def DesA (hs : Hist Θ) (x' : Experiment Θ × ℕ) (g : Hist Θ) : Prop :=
  hs = x' :: (g ++ [(revE, code (thG E (x' :: g)))]) ∧ g ≠ [] ∧ x'.1 ≠ σE ∧
    ¬ Revealed (x' :: g) ∧ g.length + 1 ≤ N ∧ v0 x' < E.uState (thG E (x' :: g))

open Classical in
/-- the disclosure at a revealed history with state `θ`: everything iff that is strictly better
than concealing (ties broken by `th0`) -/
noncomputable def revRule (hs : Hist Θ) (θ : Θ) : PMF (Finset ℕ) :=
  if vOf v0 hs < E.uState θ ∨ (vOf v0 hs = E.uState θ ∧ ∃ x' r, hs = x' :: r ∧ θ ≠ th0 x') then
    PMF.pure (Finset.Icc 1 (hs.length - 1))
  else PMF.pure ∅

open Classical in
/-- disclose the payoff-maximizing set (by designed values), the empty set first in ties -/
noncomputable def argB (hs : Hist Θ) : Finset ℕ :=
  if ∀ D ∈ (Finset.Icc 1 (hs.length - 1)).powerset, RtB E N v0 (disclosed hs D) ≤ vOf v0 hs then ∅
  else Classical.choose ((Finset.Icc 1 (hs.length - 1)).powerset.exists_max_image
    (fun D => RtB E N v0 (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)

theorem argB_mem (hs : Hist Θ) : argB E N v0 hs ⊆ Finset.Icc 1 (hs.length - 1) := by
  unfold argB
  split_ifs with h
  · exact Finset.empty_subset _
  · exact Finset.mem_powerset.1 (Classical.choose_spec ((Finset.Icc 1 (hs.length - 1)).powerset.exists_max_image
      (fun D => RtB E N v0 (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)).1

open Classical in
/-- the disclosure rule -/
noncomputable def discB (t : ℕ) (hs : Hist Θ) : PMF (Finset ℕ) :=
  if ¬ OffHead σE hs then PMF.pure ∅
  else if t = N then
    (if hd : ∃ x' g, DesA E N σE v0 hs x' g then
      PMF.pure (Finset.Icc 1 (Classical.choose (Classical.choose_spec hd)).length)
    else if hs.length = N + 1 ∧ chainOut (ejAt E Jf) hs ≠ none then
      (if odecode (A := A) Θ ((chainOut (ejAt E Jf) hs).getD 0) = none then PMF.pure ∅
        else PMF.pure (Finset.Icc 1 (hs.length - 1)))
    else if hr : Revealed hs then revRule E v0 th0 hs (Classical.choose hr)
    else PMF.pure (argB E N v0 hs))
  else
    (if hm : ∃ x' s, hs = [x', (revE, s)] then
      mixD (cc (Classical.choose hm) (decode E (Classical.choose (Classical.choose_spec hm))))
    else if hr : Revealed hs then revRule E v0 th0 hs (Classical.choose hr)
    else PMF.pure (argB E N v0 hs))

/-- the sender strategy -/
noncomputable def sigB : SenderStrategy Θ where
  init := PMF.pure σE
  next t h := nextB E N σE Jf t h
  disclose t hs := discB E N σE v0 cc Jf th0 t hs

theorem revRule_wf (hs : Hist Θ) (θ : Θ) {D : Finset ℕ} (hD : revRule E v0 th0 hs θ D ≠ 0) :
    D ⊆ Finset.Icc 1 (hs.length - 1) := by
  unfold revRule at hD
  split_ifs at hD
  · rw [pure_ne hD]
  · rw [pure_ne hD]; exact Finset.empty_subset _

theorem sigB_wf : WellFormed (sigB E N σE v0 cc Jf th0) := by
  intro t hs D hD
  simp only [sigB, discB] at hD
  split_ifs at hD with ho ht hd hc hn hr hm hr'
  all_goals first
    | (rw [pure_ne hD]; exact Finset.empty_subset _)
    | (rw [pure_ne hD]; exact argB_mem E N v0 hs)
    | exact revRule_wf E v0 th0 hs _ hD
    | (rw [pure_ne hD]; done)
    | skip
  · rw [pure_ne hD]
    obtain ⟨hx, -⟩ := Classical.choose_spec (Classical.choose_spec hd)
    intro i hi
    rw [hx]
    simp only [Finset.mem_Icc, List.length_cons, List.length_append, List.length_singleton] at hi ⊢
    omega
  · have hx := Classical.choose_spec (Classical.choose_spec hm)
    rcases mixD_support hD with rfl | rfl
    · exact Finset.empty_subset _
    · rw [hx]; intro i hi; simp at hi ⊢; omega

end Bnd

end SelectiveDisclosure


/-! Refined lexicographic CPS: the receiver belief at an on-path head set `[x]` is the naive
posterior, for any strategy that starts with `σE` and stops and conceals after it. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace InfraR

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (G : SenderStrategy Θ) (R : GenRank Θ K) (σE : Experiment Θ)

/-- the on-path head behaviour -/
structure OnHead : Prop where
  init : G.init = PMF.pure σE
  next : ∀ t (x : Experiment Θ × ℕ) r, x.1 = σE → G.next t (x :: r) = PMF.pure none
  disc : ∀ t (x : Experiment Θ × ℕ) r, x.1 = σE → G.disclose t (x :: r) = PMF.pure ∅

variable {E G R σE}

theorem OnHead.devsQ_nil (H : OnHead G σE) (t : ℕ) {x : Experiment Θ × ℕ} (hx : x.1 = σE) :
    devsQ G t [x] ∅ = [] := by
  simp only [devsQ, prefDevs, expDevs, stopDevs, discDevs, H.init, hx, H.next t x [] hx,
    H.disc t x [] hx]
  simp [PMF.pure_apply]

theorem OnHead.devsQ_eq (H : OnHead G σE) {t : ℕ} {x : Experiment Θ × ℕ} (hx : x.1 = σE)
    {hs : Hist Θ} {D : Finset ℕ} (hd : disclosed hs D = [x]) (h0 : devsQ G t hs D = []) :
    hs = [x] ∧ D = ∅ := by
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => simp [disclosed] at hd
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : y = x := by simp only [disclosed, List.cons.injEq] at hd; exact hd.1
  subst hy
  simp only [devsQ, List.append_eq_nil_iff] at h0
  obtain ⟨⟨hp, -⟩, hdd⟩ := h0
  have hr : r = [] := by
    cases r with
    | nil => rfl
    | cons z r' =>
      exfalso
      simp only [prefDevs, expDevs, List.append_eq_nil_iff] at hp
      have := hp.2.1
      simp only [H.next t y [] hx, PMF.pure_apply] at this
      simp at this
  subst hr
  refine ⟨rfl, ?_⟩
  simp only [discDevs, H.disc t y [] hx] at hdd
  by_contra hD
  simp [PMF.pure_apply, hD] at hdd

theorem OnHead.Fd_one (H : OnHead G σE) (t : ℕ) {x : Experiment Θ × ℕ} (hx : x.1 = σE) :
    Fd G t [x] ∅ = 1 := by
  rw [Fd, H.devsQ_nil t hx, forced_nil]
  simp only [stratF, stratPath, stratStep, H.init, hx, H.next t x [] hx, H.disc t x [] hx]
  split_ifs <;> simp

/-- the weight of the on-path set `[x]` in its first class -/
theorem OnHead.S_on (H : OnHead G σE) (p : PMF ℕ) {x : Experiment Θ × ℕ} (hx : x.1 = σE) (θ : Θ) :
    (genLex E p G R).S (recvInfo p [x] ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls (R.κ' 0 [])) =
      E.prior θ * (lik θ [x] * 1) := by
  rw [genLex_S_theta E p _ R (recvInfo p [x])
    {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x]} θ _ ?hX]
  case hX =>
    intro q hpos
    constructor
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
  congr 1
  have hsupp : Function.support (fun q : ℕ × Hist Θ × Finset ℕ =>
      {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x]} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = R.κ' 0 []}.indicator
        (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q) ⊆
      Set.range (fun t : ℕ => (t, [x], (∅ : Finset ℕ))) := by
    intro q hq
    by_contra hn
    apply hq
    apply Set.indicator_of_notMem
    rintro ⟨⟨-, hd⟩, -, hk⟩
    have h0 := R.inj _ _ _ _ hk
    obtain ⟨h1, h2⟩ := H.devsQ_eq hx hd h0
    exact hn ⟨q.1, by ext <;> simp [h1, h2]⟩
  rw [← Function.Injective.tsum_eq (fun a b h => by simpa using h) hsupp]
  have : ∀ t : ℕ, {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x]} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = R.κ' 0 []}.indicator
        (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) (t, [x], ∅) =
        p t * lik θ [x] := by
    intro t
    by_cases hpt : p t = 0
    · rw [hpt, zero_mul]
      exact Set.indicator_of_notMem (fun h => h.2.1.1 hpt) _
    · have hF : Feas0 p t [x] ∅ := ⟨hpt, by simp, by simp, by simp⟩
      rw [Set.indicator_of_mem]
      · simp only [H.Fd_one t hx, mul_one]
      · refine ⟨⟨hF, by simp [disclosed]⟩, hF, ?_⟩
        show R.κ' t (devsQ G t [x] ∅) = R.κ' 0 []
        rw [H.devsQ_nil t hx]
        exact R.share t 0 [] (by simp)
  simp only [this]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, mul_one]

/-- **On-path beliefs.** At the on-path receiver set `[x]` the receiver's belief is the naive
posterior. -/
theorem OnHead.recvBelief_on (H : OnHead G σE) (p : PMF ℕ) {x : Experiment Θ × ℕ} (hx : x.1 = σE)
    (hne : (recvInfo p [x]).Nonempty) (θ : Θ) :
    recvBelief (genLex E p G R).nu p [x] θ = naiveBelief E [x] θ := by
  refine (genLex E p G R).recvBelief_naive E [x] (R.κ' 0 []) ?_ ?_ [x] 1
    one_ne_zero ENNReal.one_ne_top (H.S_on p hx) θ
  · obtain ⟨P, hP⟩ := hne
    refine ⟨⟨P.θ, P.t, [x], ∅⟩, ⟨⟨hP.1.1, by simp, by simp, ?_, by simp⟩, by simp [disclosed]⟩, ?_⟩
    · intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      have h1 := hP.1.2.2.2.1
      have h2 := hP.2
      obtain ⟨z, r, hz⟩ : ∃ z r, P.hs = z :: r := by
        cases hh : P.hs with
        | nil => exact absurd hh hP.1.2.1
        | cons z r => exact ⟨z, r, rfl⟩
      rw [hz] at h2 h1
      simp only [disclosed, List.cons.injEq] at h2
      rw [← h2.1]
      exact h1 z (by simp)
    · show R.κ' P.t (devsQ G P.t [x] ∅) = R.κ' 0 []
      rw [H.devsQ_nil P.t hx]
      exact R.share P.t 0 [] (by simp)
  · intro P hP
    show R.κ' 0 [] ≤ R.κ' P.t (devs G P)
    rw [R.share 0 P.t [] (by simp)]
    rcases eq_or_ne (devs G P) [] with h0 | h0
    · rw [h0]
    · have := R.mono P.t [] _ h0
      simp only [List.nil_append] at this
      exact this.le

end InfraR

end SelectiveDisclosure


/-! Refined lexicographic CPS: two generic belief computations. If every play of the first class
meeting a receiver set has the same state, the belief is the point mass on it; if every such play
has the same type, history and disclosure, the belief is the naive posterior of that history. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace InfraR

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

theorem stratStep_le_one' (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stratStep G t pre ys ≤ 1 := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stratStep]
  | cons y ys ih =>
    intro pre
    simp only [stratStep]
    exact mul_le_one' (PMF.coe_le_one _ _) (ih _)

theorem stratF_le_one' (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    stratF G t hs D ≤ 1 := by
  unfold stratF
  refine mul_le_one' (mul_le_one' ?_ ?_) (PMF.coe_le_one _ _)
  · cases hs with
    | nil => simp [stratPath]
    | cons x r => exact mul_le_one' (PMF.coe_le_one _ _) (stratStep_le_one' G t r _)
  · split_ifs
    · exact PMF.coe_le_one _ _
    · exact le_rfl

theorem Fd_le_one' (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Fd G t hs D ≤ 1 :=
  stratF_le_one' _ _ _ _

theorem Fd_ne_zero' (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (P : Play Θ)
    (hP : Feasible p P) : Fd G P.t P.hs P.D ≠ 0 := by
  have h := playLaw_forced_ne_zero E p G P hP
  rw [playLaw_factor E p _ P hP] at h
  intro h0
  apply h
  rw [show stratF (forced G (devs G P)) P.t P.hs P.D = Fd G P.t P.hs P.D from rfl, h0, mul_zero]

/-- **Point-mass beliefs.** -/
theorem LexData.recvBelief_single {p : PMF ℕ} (L : LexData Θ K p) (h : Hist Θ) (k : K)
    (hk : ∃ P ∈ recvInfo p h, L.κ P = k) (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P) (θs : Θ)
    (hθ : ∀ P ∈ recvInfo p h, L.κ P = k → P.θ = θs) (θ : Θ) :
    recvBelief L.nu p h θ = if θ = θs then 1 else 0 := by
  have hsub : recvInfo p h ∩ feasibleSet p = recvInfo p h :=
    Set.inter_eq_left.2 fun P hP => hP.1
  obtain ⟨P0, hP0, hP0k⟩ := hk
  have hB : (recvInfo p h ∩ feasibleSet p).Nonempty := ⟨P0, hP0, hP0.1⟩
  have hkey : L.key _ hB = k := L.key_eq _ hB k ⟨P0, ⟨hP0, hP0.1⟩, hP0k⟩ (fun P hP => hmin P hP.1)
  unfold recvBelief
  rw [L.nu_eq _ _ hB, hkey]
  split_ifs with he
  · subst he
    have hset : recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k = recvInfo p h ∩ L.cls k := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hθ P h1 h3.2⟩, h3⟩
    rw [hset, ENNReal.div_self]
    · simp
    · have := L.S_cls_pos _ hB; rwa [hkey] at this
    · exact L.S_cls_ne_top _ k
  · have hset : recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k = ∅ := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact he (h2 ▸ hθ P h1 h3.2)
    rw [hset, L.S_empty_of rfl, ENNReal.zero_div, ENNReal.toReal_zero]

/-- **Naive beliefs from a single coordinate triple.** -/
theorem recvBelief_coords (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) (h : Hist Θ) (t0 : ℕ) (H : Hist Θ) (D0 : Finset ℕ)
    (hk : ∃ P ∈ recvInfo p h, P.t = t0 ∧ P.hs = H ∧ P.D = D0)
    (hmin : ∀ P ∈ recvInfo p h, R.κ' t0 (devsQ G t0 H D0) ≤ R.κ' P.t (devs G P))
    (hco : ∀ P ∈ recvInfo p h, R.κ' P.t (devs G P) = R.κ' t0 (devsQ G t0 H D0) →
      P.t = t0 ∧ P.hs = H ∧ P.D = D0)
    (θ : Θ) : recvBelief (genLex E p G R).nu p h θ = naiveBelief E H θ := by
  obtain ⟨P0, hP0, ht0, hH0, hD0⟩ := hk
  have hpt : p t0 ≠ 0 := ht0 ▸ hP0.1.1
  have hFd : Fd G t0 H D0 ≠ 0 := by
    have := Fd_ne_zero' E p G P0 hP0.1
    rwa [ht0, hH0, hD0] at this
  refine (genLex E p G R).recvBelief_naive E h (R.κ' t0 (devsQ G t0 H D0)) ⟨P0, hP0, ?_⟩
    (fun P hP => hmin P hP) H (p t0 * Fd G t0 H D0) (mul_ne_zero hpt hFd)
    (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (Fd_le_one' G t0 H D0))) ?_ θ
  · show R.κ' P0.t (devs G P0) = _
    rw [devs_eq, ht0, hH0, hD0]
  · intro θ
    rw [genLex_S_theta E p _ R (recvInfo p h)
      {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = h} θ _ ?hX]
    case hX =>
      intro q hpos
      constructor
      · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
      · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
    congr 1
    rw [tsum_eq_single (t0, H, D0)]
    · rw [Set.indicator_of_mem]
      · show p t0 * lik θ H * Fd G t0 H D0 = lik θ H * (p t0 * Fd G t0 H D0)
        ring
      · refine ⟨⟨⟨hpt, ?_, ?_, ?_⟩, ?_⟩, ⟨hpt, ?_, ?_, ?_⟩, rfl⟩
        all_goals first
          | (rw [← hH0]; exact hP0.1.2.1)
          | (rw [← hH0, ← ht0]; exact hP0.1.2.2.1)
          | (rw [← hH0, ← hD0]; exact hP0.1.2.2.2.2)
          | (simp only; rw [← hH0, ← hD0]; exact hP0.2)
    · intro q hq
      by_cases hpos : ∀ x ∈ q.2.1, x.1 θ x.2 ≠ 0
      · apply Set.indicator_of_notMem
        rintro ⟨⟨hF, hd⟩, -, hkq⟩
        apply hq
        have := hco ⟨θ, q.1, q.2.1, q.2.2⟩ ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩ hkq
        obtain ⟨q1, q2, q3⟩ := q
        simp only at this
        rw [this.1, this.2.1, this.2.2]
      · by_cases hm : q ∈ {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
            Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = h} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
            R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = R.κ' t0 (devsQ G t0 H D0)}
        · rw [Set.indicator_of_mem hm, lik_eq_zero hpos]; simp
        · exact Set.indicator_of_notMem hm _

end InfraR

end SelectiveDisclosure


/-! Bounded support: beliefs at full-length receiver sets (only the largest type reaches them, by
disclosing everything, so the belief is the naive posterior), and the on-path head behaviour of
the bounded strategy. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace InfraR

open Play Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

theorem disclosed_length_le (hs : Hist Θ) (D : Finset ℕ) :
    (disclosed hs D).length ≤ hs.length := by
  cases hs with
  | nil => simp [disclosed]
  | cons x r =>
    simp only [disclosed, List.length_cons, List.length_map, add_le_add_iff_right]
    exact (List.length_filter_le _ _).trans (by simp)

theorem disclosed_full {hs : Hist Θ} {D : Finset ℕ}
    (hl : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs ∧ ∀ i ∈ Finset.Icc 1 (hs.length - 1), i ∈ D := by
  cases hs with
  | nil => simp [disclosed]
  | cons x r =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at hl ⊢
    have hl' : (List.filter (fun y => decide (y.2 ∈ D)) (r.zipIdx 1)).length =
        (r.zipIdx 1).length := by rw [hl, List.length_zipIdx]
    have hall := List.length_filter_eq_length_iff.1 hl'
    refine ⟨?_, ?_⟩
    · congr 1
      rw [List.filter_eq_self.2 hall]
      exact List.zipIdx_map_fst 1 r
    · intro i hi
      simp only [Finset.mem_Icc, Nat.add_sub_cancel] at hi
      have hmem : (r[i - 1]'(by omega), i) ∈ r.zipIdx 1 := by
        rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
        refine ⟨hi.1, ?_⟩
        simp only [List.getElem?_eq_getElem (show i - 1 < r.length by omega)]
      have := hall _ hmem
      simpa using this

/-- the plays reaching a full-length receiver set -/
theorem full_coords {p : PMF ℕ} {N : ℕ} (hmax : ∀ t, N < t → p t = 0) {h : Hist Θ}
    (hl : h.length = N + 1) {P : Play Θ} (hP : P ∈ recvInfo p h) :
    P.t = N ∧ P.hs = h ∧ P.D = Finset.Icc 1 N := by
  obtain ⟨hF, hd⟩ := hP
  have h1 := disclosed_length_le P.hs P.D
  rw [hd, hl] at h1
  have h2 := hF.2.2.1
  have htN : P.t ≤ N := by
    by_contra hc
    exact hF.1 (hmax _ (by omega))
  have hlen : P.hs.length = N + 1 := by omega
  have hfull := disclosed_full (hs := P.hs) (D := P.D) (by rw [hd, hl, hlen])
  refine ⟨by omega, hfull.1.symm.trans hd, ?_⟩
  apply Finset.Subset.antisymm
  · have := hF.2.2.2.2; rwa [hlen, Nat.add_sub_cancel] at this
  · intro i hi; exact hfull.2 i (by rwa [hlen, Nat.add_sub_cancel])

/-- **Full-length sets carry the naive belief.** -/
theorem recvBelief_full (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) {N : ℕ} (hmax : ∀ t, N < t → p t = 0) {h : Hist Θ}
    (hl : h.length = N + 1) (hne : (recvInfo p h).Nonempty) (θ : Θ) :
    recvBelief (genLex E p G R).nu p h θ = naiveBelief E h θ := by
  obtain ⟨P0, hP0⟩ := hne
  refine recvBelief_coords E p G R h N h (Finset.Icc 1 N) ⟨P0, hP0, full_coords hmax hl hP0⟩
    (fun P hP => ?_) (fun P hP _ => full_coords hmax hl hP) θ
  obtain ⟨h1, h2, h3⟩ := full_coords hmax hl hP
  rw [devs_eq, h1, h2, h3]

end InfraR

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem sigB_onHead : OnHead (sigB E N σE v0 cc Jf th0) σE where
  init := rfl
  next t x r hx := by
    show nextB E N σE Jf t (x :: r) = _
    unfold nextB; rw [if_neg (not_offHead σE hx r)]
  disc t x r hx := by
    show discB E N σE v0 cc Jf th0 t (x :: r) = _
    unfold discB; rw [if_pos (not_offHead σE hx r)]

end Bnd

end SelectiveDisclosure


/-! Bounded support: generic facts about refined signatures and the components of the rank key. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR

variable {Θ : Type u} [Fintype Θ] [DecidableEq Θ]

theorem expDevs_exp' (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), ∀ e ∈ expDevs G t pre ys, ∃ σ o, e.2 = SAct.exp σ o ∧ (σ, o) ∈ ys := by
  intro ys
  induction ys with
  | nil => intro pre e he; simp [expDevs] at he
  | cons y ys ih =>
    intro pre e he
    simp only [expDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨_, _, rfl, by simp⟩
      · simp at he
    · obtain ⟨σ, o, h1, h2⟩ := ih _ e he
      exact ⟨σ, o, h1, List.mem_cons_of_mem _ h2⟩

theorem prefDevs_exp' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) :
    ∀ e ∈ prefDevs G t h, ∃ σ o, e.2 = SAct.exp σ o ∧ (σ, o) ∈ h := by
  intro e he
  cases h with
  | nil => simp [prefDevs] at he
  | cons x0 r =>
    simp only [prefDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨_, _, rfl, by simp⟩
      · simp at he
    · obtain ⟨σ, o, h1, h2⟩ := expDevs_exp' G t r [x0] e he
      exact ⟨σ, o, h1, List.mem_cons_of_mem _ h2⟩

theorem nDisc_prefDevs' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) : nDisc (prefDevs G t h) = 0 := by
  unfold nDisc
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨σ, o, hσ, -⟩ := prefDevs_exp' G t h e he
  obtain ⟨i, a⟩ := e
  simp only at hσ; subst hσ; simp [isDisc]

theorem nStop_prefDevs' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) : nStop (prefDevs G t h) = 0 := by
  unfold nStop
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨σ, o, hσ, -⟩ := prefDevs_exp' G t h e he
  obtain ⟨i, a⟩ := e
  simp only at hσ; subst hσ; simp [isStop]

theorem nDisc_stopDevs' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) : nDisc (stopDevs G t h) = 0 := by
  unfold stopDevs; split_ifs <;> simp [nDisc, isDisc]

theorem nStop_discDevs' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (D : Finset ℕ) :
    nStop (discDevs G t h D) = 0 := by
  unfold discDevs; split_ifs <;> simp [nStop, isStop]

theorem nDisc_devsQ_of' (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (h : G.disclose t hs D ≠ 0) : nDisc (devsQ G t hs D) = 0 := by
  unfold devsQ discDevs
  rw [if_neg h, List.append_nil, nDisc_append, nDisc_prefDevs', nDisc_stopDevs']

theorem nDisc_devsQ_le (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    nDisc (devsQ G t hs D) ≤ 1 := by
  unfold devsQ discDevs
  rw [nDisc_append, nDisc_append, nDisc_prefDevs', nDisc_stopDevs']
  split_ifs
  · simp only [zero_add, nDisc]; exact (List.length_filter_le _ _).trans (by simp)
  · simp [nDisc]

theorem disclose_ne_of_nDisc {G : SenderStrategy Θ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ}
    (h : nDisc (devsQ G t hs D) = 0) : G.disclose t hs D ≠ 0 := by
  intro h0
  unfold devsQ discDevs at h
  rw [if_pos h0, nDisc_append] at h
  simp [nDisc, isDisc] at h

theorem nStop_devsQ (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    nStop (devsQ G t hs D) = nStop (stopDevs G t hs) := by
  unfold devsQ
  rw [nStop_append, nStop_append, nStop_prefDevs', nStop_discDevs']; simp

theorem stopDevs_nil_of_nStop {G : SenderStrategy Θ} {t : ℕ} {hs : Hist Θ}
    (h : nStop (stopDevs G t hs) = 0) : ¬ (hs.length ≤ t ∧ G.next t hs none = 0) := by
  intro hc
  unfold stopDevs at h
  rw [if_pos hc] at h
  simp [nStop, isStop] at h

/-- the experiment entries of a signature come from the history -/
theorem exp_mem_devsQ {G : SenderStrategy Θ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ} {k : ℕ}
    {σ : Experiment Θ} {o : ℕ} (h : (k, SAct.exp σ o) ∈ devsQ G t hs D) : (σ, o) ∈ hs := by
  unfold devsQ at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨σ', o', h1, h2⟩ := prefDevs_exp' G t hs _ h
    simp only [SAct.exp.injEq] at h1
    rw [h1.1, h1.2]; exact h2
  · unfold stopDevs at h; split_ifs at h <;> simp at h
  · unfold discDevs at h; split_ifs at h <;> simp at h

/-! ### First experiment entries -/

theorem firstExp_none (t : ℕ) : ∀ (l : Sig Θ), (∀ e ∈ l, e.1 < t) → firstExp t l = none := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro hl
    obtain ⟨k, act⟩ := a
    have hk : k < t := hl (k, act) (by simp)
    have hr := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    cases act with
    | exp σ o => simp only [firstExp]; rw [if_neg (by omega)]; exact hr
    | stop => simp only [firstExp]; exact hr
    | disc D => simp only [firstExp]; exact hr

theorem firstExp_append_none (t : ℕ) : ∀ (l m : Sig Θ), firstExp t l = none →
    firstExp t (l ++ m) = firstExp t m := by
  intro l
  induction l with
  | nil => intro m _; rfl
  | cons a r ih =>
    intro m hl
    obtain ⟨k, act⟩ := a
    cases act with
    | exp σ o =>
      simp only [List.cons_append, firstExp] at hl ⊢
      split_ifs at hl ⊢ with hk
      · exact ih m hl
    | stop => simp only [List.cons_append, firstExp] at hl ⊢; exact ih m hl
    | disc D => simp only [List.cons_append, firstExp] at hl ⊢; exact ih m hl

theorem firstExp_cons_self (t : ℕ) (σ : Experiment Θ) (o : ℕ) (m : Sig Θ) :
    firstExp t ((t, SAct.exp σ o) :: m) = some σ := by
  simp [firstExp]

/-! ### Comparing rank keys component by component -/

variable (rev : Experiment Θ) (rk : ℕ → ℕ) (N : ℕ)

theorem key_le_nDisc {t t' : ℕ} {s s' : Sig Θ} (h : key rev rk N t s ≤ key rev rk N t' s') :
    nDisc s ≤ nDisc s' := by
  unfold key at h
  rw [Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem key_le_dd {t t' : ℕ} {s s' : Sig Θ} (h : key rev rk N t s ≤ key rev rk N t' s')
    (h1 : nDisc s = nDisc s') : dd rev s ≤ dd rev s' := by
  unfold key at h
  rw [Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨-, h⟩
  · simp only at h; omega
  · rw [Prod.Lex.toLex_le_toLex] at h
    rcases h with h | ⟨h, -⟩
    · exact h.le
    · exact h.le

theorem key_le_cth {t t' : ℕ} {s s' : Sig Θ} (h : key rev rk N t s ≤ key rev rk N t' s')
    (h1 : nDisc s = nDisc s') (h2 : dd rev s = dd rev s') : cth rev rk s ≤ cth rev rk s' := by
  unfold key at h
  simp only [Prod.Lex.toLex_le_toLex, h1, h2, lt_self_iff_false, false_or, true_and] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem key_le_nStop {t t' : ℕ} {s s' : Sig Θ} (h : key rev rk N t s ≤ key rev rk N t' s')
    (h1 : nDisc s = nDisc s') (h2 : dd rev s = dd rev s') (h3 : cth rev rk s = cth rev rk s') :
    nStop s ≤ nStop s' := by
  unfold key at h
  simp only [Prod.Lex.toLex_le_toLex, h1, h2, h3, lt_self_iff_false, false_or, true_and] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem key_le_exh {t t' : ℕ} {s s' : Sig Θ} (h : key rev rk N t s ≤ key rev rk N t' s')
    (h1 : nDisc s = nDisc s') (h2 : dd rev s = dd rev s') (h3 : cth rev rk s = cth rev rk s')
    (h4 : nStop s = nStop s') : exh t s ≤ exh t' s' := by
  unfold key at h
  simp only [Prod.Lex.toLex_le_toLex, h1, h2, h3, h4, lt_self_iff_false, false_or, true_and] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem key_le_fl {t t' : ℕ} {s s' : Sig Θ} (h : key rev rk N t s ≤ key rev rk N t' s')
    (h1 : nDisc s = nDisc s') (h2 : dd rev s = dd rev s') (h3 : cth rev rk s = cth rev rk s')
    (h4 : nStop s = nStop s') (h5 : exh t s = exh t' s') : fl rev t s ≤ fl rev t' s' := by
  unfold key at h
  simp only [Prod.Lex.toLex_le_toLex, h1, h2, h3, h4, h5, lt_self_iff_false, false_or,
    true_and] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-! ### Designated tails -/

theorem dd_of_nDisc {s : Sig Θ} (h : nDisc s = 0) : dd rev s = 1 := by
  unfold dd
  rw [if_pos]
  unfold desTail
  match hr : s.reverse with
  | [] => rfl
  | (k, SAct.disc D) :: _ =>
    exfalso
    have hm : (k, SAct.disc D) ∈ s := by rw [← List.mem_reverse, hr]; simp
    have : 0 < nDisc s := List.length_pos_of_mem (List.mem_filter.2 ⟨hm, by simp [isDisc]⟩)
    omega
  | (_, SAct.exp _ _) :: _ => rfl
  | (_, SAct.stop) :: _ => rfl

theorem cth_of_dd {s : Sig Θ} (h : dd rev s = 1) : cth rev rk s = 0 := by
  unfold dd at h; unfold cth
  split_ifs at h with h1
  rw [h1]

theorem desTail_some {s : Sig Θ} {o : ℕ} (h : desTail rev s = some o) :
    ∃ k, (k, SAct.exp rev o) ∈ s := by
  unfold desTail at h
  match hr : s.reverse with
  | (_, SAct.disc _) :: (k, SAct.exp σ o') :: _ =>
    rw [hr] at h
    simp only at h
    split_ifs at h with hσ
    · simp only [Option.some.injEq] at h
      subst hσ h
      exact ⟨k, by rw [← List.mem_reverse, hr]; simp⟩
  | [] => rw [hr] at h; simp at h
  | [_] => rw [hr] at h; cases ‹ℕ × SAct Θ› with | mk a b => cases b <;> simp at h
  | (_, SAct.disc _) :: (_, SAct.stop) :: _ => rw [hr] at h; simp at h
  | (_, SAct.disc _) :: (_, SAct.disc _) :: _ => rw [hr] at h; simp at h
  | (_, SAct.exp _ _) :: _ :: _ => rw [hr] at h; simp at h
  | (_, SAct.stop) :: _ :: _ => rw [hr] at h; simp at h

theorem cth_of_desTail {s : Sig Θ} {o : ℕ} (h : desTail rev s = some o) : cth rev rk s = rk o := by
  unfold cth; rw [h]

theorem dd_zero {s : Sig Θ} (h : dd rev s = 0) : ∃ o, desTail rev s = some o := by
  unfold dd at h
  split_ifs at h with h1
  exact Option.ne_none_iff_exists'.1 h1

end Bnd

end SelectiveDisclosure


/-! Bounded support: the experimenting rule of the bounded strategy, case by case, and the shape of
chains. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem nextB_chain {h : Hist Θ} (ho : OffHead σE h) (hc : chainOut (ejAt E Jf) h ≠ none) :
    nextB E N σE Jf N h = PMF.pure (some unifE) := by
  unfold nextB; rw [if_pos ho, if_pos rfl, if_pos hc]

theorem nextB_N_rev {h : Hist Θ} (ho : OffHead σE h) (hc : chainOut (ejAt E Jf) h = none)
    (hr : Revealed h) : nextB E N σE Jf N h = PMF.pure none := by
  unfold nextB; rw [if_pos ho, if_pos rfl, if_neg (not_not.2 hc), if_pos hr]

theorem nextB_N_ej {h : Hist Θ} (ho : OffHead σE h) (hc : chainOut (ejAt E Jf) h = none)
    (hr : ¬ Revealed h) : nextB E N σE Jf N h = PMF.pure (some (ejAt E Jf h)) := by
  unfold nextB; rw [if_pos ho, if_pos rfl, if_neg (not_not.2 hc), if_neg hr]

theorem nextB_t_rev {t : ℕ} (ht : t ≠ N) {h : Hist Θ} (ho : OffHead σE h) (hr : Revealed h) :
    nextB E N σE Jf t h = PMF.pure none := by
  unfold nextB; rw [if_pos ho, if_neg ht, if_pos hr]

theorem nextB_t_nr {t : ℕ} (ht : t ≠ N) {h : Hist Θ} (ho : OffHead σE h) (hr : ¬ Revealed h) :
    nextB E N σE Jf t h = PMF.pure (some revE) := by
  unfold nextB; rw [if_pos ho, if_neg ht, if_neg hr]

/-- at a non-revealed off-path node nobody stops -/
theorem nextB_none_nr (t : ℕ) {h : Hist Θ} (ho : OffHead σE h) (hr : ¬ Revealed h) :
    nextB E N σE Jf t h none = 0 := by
  by_cases ht : t = N
  · subst ht
    by_cases hc : chainOut (ejAt E Jf) h = none
    · rw [nextB_N_ej E t σE Jf ho hc hr]; simp [PMF.pure_apply]
    · rw [nextB_chain E t σE Jf ho hc]; simp [PMF.pure_apply]
  · rw [nextB_t_nr E N σE Jf ht ho hr]; simp [PMF.pure_apply]

/-- at a revealed off-path node outside a chain everybody stops -/
theorem nextB_none_rev (t : ℕ) {h : Hist Θ} (ho : OffHead σE h) (hr : Revealed h)
    (hc : chainOut (ejAt E Jf) h = none) : nextB E N σE Jf t h = PMF.pure none := by
  by_cases ht : t = N
  · subst ht; exact nextB_N_rev E t σE Jf ho hc hr
  · exact nextB_t_rev E N σE Jf ht ho hr

/-- revE is never prescribed to type `N` at a non-revealed node, nor anywhere in a chain -/
theorem nextB_N_revE {h : Hist Θ} (ho : OffHead σE h) (hr : ¬ Revealed h) :
    nextB E N σE Jf N h (some revE) = 0 := by
  by_cases hc : chainOut (ejAt E Jf) h = none
  · rw [nextB_N_ej E N σE Jf ho hc hr]
    rw [PMF.pure_apply]
    exact if_neg (fun he => ejE_ne_revE E (Jf h) (naiveBelief E h) (Option.some.inj he).symm)
  · rw [nextB_chain E N σE Jf ho hc]
    rw [PMF.pure_apply, if_neg (fun he => unifE_ne_revE E (Option.some.inj he).symm)]

include E in
theorem ejE_ne_unifE (J : Θ → Option A → ℝ) (b : Θ → ℝ) : ejE J b ≠ (unifE : Experiment Θ) := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  obtain ⟨o, ho⟩ := (ejE J b θ).support_nonempty
  have h2 : (unifE : Experiment Θ) θ o ≠ 0 := by rw [← h1]; exact (PMF.mem_support_iff _ _).1 ho
  have h3 : o = 0 := by
    by_contra hc; apply h2; simp [unifE, PMF.pure_apply, hc]
  subst h3
  have h4 : (ejE J b θ) 0 ≠ 0 := (PMF.mem_support_iff _ _).1 ho
  unfold ejE at h4
  rw [← PMF.mem_support_iff, PMF.support_map] at h4
  obtain ⟨a, -, ha⟩ := h4
  have := code_lt_ocode (A := A) θ a
  have := three_le_code θ
  omega

/-- the chain value after appending the recommendation of a non-chain prefix -/
theorem chainOut_snoc_ejAt {h : Hist Θ} (hne : h ≠ []) (s : ℕ) :
    chainOut (ejAt E Jf) (h ++ [(ejAt E Jf h, s)]) = some s :=
  chainOut_snoc_ej (ejAt E Jf) h hne s (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))

/-- a history ending with the revealing experiment is not a chain -/
theorem chainOut_snoc_revE (h : Hist Θ) (s : ℕ) :
    chainOut (ejAt E Jf) (h ++ [(revE, s)]) = none := by
  unfold chainOut
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, chainR]
  rw [if_neg (fun he => unifE_ne_revE E (congrArg Prod.fst he).symm),
    if_neg (fun he => ejE_ne_revE E _ _ he.2.symm)]

end Bnd

end SelectiveDisclosure


/-! Bounded support: prescribed disclosures that reach a non-revealed partial off-path set are
either the designated one (kind A) or a strict improvement chosen by `argB`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem DesA_unique {hs : Hist Θ} {a a' : Experiment Θ × ℕ} {g g' : Hist Θ}
    (h1 : DesA E N σE v0 hs a g) (h2 : DesA E N σE v0 hs a' g') : a = a' ∧ g = g' := by
  have := h1.1.symm.trans h2.1
  simp only [List.cons.injEq] at this
  refine ⟨this.1, (List.append_inj' this.2 (by simp)).1⟩

theorem discB_desA {hs : Hist Θ} {x' : Experiment Θ × ℕ} {g : Hist Θ}
    (hd : DesA E N σE v0 hs x' g) :
    discB E N σE v0 cc Jf th0 N hs = PMF.pure (Finset.Icc 1 g.length) := by
  have hoff : OffHead σE hs := ⟨x', _, hd.1, hd.2.2.1⟩
  have hex : ∃ x' g, DesA E N σE v0 hs x' g := ⟨x', g, hd⟩
  unfold discB
  rw [if_neg (not_not.2 hoff), if_pos rfl, dif_pos hex]
  have := Classical.choose_spec (Classical.choose_spec hex)
  rw [(DesA_unique E N σE v0 this hd).2]

theorem disclosed_empty' (hs : Hist Θ) (x' : Experiment Θ × ℕ) (r : Hist Θ) (h : hs = x' :: r) :
    disclosed hs ∅ = [x'] := by subst h; exact disclosed_empty x' r

theorem disclosed_all_eq (hs : Hist Θ) : disclosed hs (Finset.Icc 1 (hs.length - 1)) = hs :=
  disclosed_all' hs _ subset_rfl

/-- `argB` either conceals or strictly beats concealing -/
theorem argB_gt (hs : Hist Θ) (hne : argB E N v0 hs ≠ ∅) :
    vOf v0 hs < RtB E N v0 (disclosed hs (argB E N v0 hs)) := by
  unfold argB at hne ⊢
  by_cases h : ∀ D ∈ (Finset.Icc 1 (hs.length - 1)).powerset, RtB E N v0 (disclosed hs D) ≤ vOf v0 hs
  · rw [if_pos h] at hne; exact absurd rfl hne
  rw [if_neg h]
  push_neg at h
  obtain ⟨D0, hD0, hlt⟩ := h
  exact hlt.trans_le ((Classical.choose_spec ((Finset.Icc 1 (hs.length - 1)).powerset.exists_max_image
      (fun D => RtB E N v0 (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)).2 D0 hD0)

theorem revRule_support {hs : Hist Θ} {θ : Θ} {D : Finset ℕ} (h : revRule E v0 th0 hs θ D ≠ 0) :
    D = Finset.Icc 1 (hs.length - 1) ∨ D = ∅ := by
  unfold revRule at h
  split_ifs at h
  · left; exact pure_ne h
  · right; exact pure_ne h

/-- **Classification of prescribed disclosures** reaching a non-revealed partial set. -/
theorem presc_partial {t : ℕ} {hs : Hist Θ} {D : Finset ℕ} {x' : Experiment Θ × ℕ} {g : Hist Θ}
    (hg : g ≠ []) (hlen : g.length + 1 ≤ N) (hnr : ¬ Revealed (x' :: g)) (hS : (St hs).Nonempty)
    (hd : disclosed hs D = x' :: g) (hD : discB E N σE v0 cc Jf th0 t hs D ≠ 0) :
    (t = N ∧ DesA E N σE v0 hs x' g ∧ D = Finset.Icc 1 g.length) ∨
      (D = argB E N v0 hs ∧ ¬ Revealed hs ∧
        ¬ (t = N ∧ hs.length = N + 1 ∧ chainOut (ejAt E Jf) hs ≠ none) ∧
        v0 x' < RtB E N v0 (x' :: g)) := by
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => simp [disclosed] at hd
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : y = x' := by simp only [disclosed, List.cons.injEq] at hd; exact hd.1
  subst hy
  have hne1 : y :: g ≠ [y] := by simpa using hg
  have hdl := disclosed_length_le (y :: r) D
  rw [hd] at hdl
  -- the all-disclosure gives the whole history, which cannot be the partial set
  have hall : ∀ D', D' = Finset.Icc 1 ((y :: r).length - 1) → disclosed (y :: r) D' = y :: g →
      Revealed (y :: r) → False := by
    intro D' hD' hd' hr
    rw [hD', disclosed_all_eq] at hd'
    exact hnr (hd' ▸ hr)
  by_cases hoff : OffHead σE (y :: r)
  swap
  · unfold discB at hD; rw [if_pos hoff] at hD
    obtain rfl := pure_ne hD
    rw [disclosed_empty] at hd; exact absurd hd.symm hne1
  have harg : D = argB E N v0 (y :: r) → ¬ Revealed (y :: r) →
      ¬ (t = N ∧ (y :: r).length = N + 1 ∧ chainOut (ejAt E Jf) (y :: r) ≠ none) →
      (t = N ∧ DesA E N σE v0 (y :: r) y g ∧ D = Finset.Icc 1 g.length) ∨
      (D = argB E N v0 (y :: r) ∧ ¬ Revealed (y :: r) ∧
        ¬ (t = N ∧ (y :: r).length = N + 1 ∧ chainOut (ejAt E Jf) (y :: r) ≠ none) ∧
        v0 y < RtB E N v0 (y :: g)) := by
    intro h1 h2 h3
    right
    refine ⟨h1, h2, h3, ?_⟩
    have hne : argB E N v0 (y :: r) ≠ ∅ := by
      intro h0; rw [h1, h0, disclosed_empty] at hd; exact hne1 hd.symm
    have := argB_gt E N v0 (y :: r) hne
    rwa [← h1, hd] at this
  by_cases ht : t = N
  · subst ht
    by_cases hdA : ∃ a g', DesA E t σE v0 (y :: r) a g'
    · obtain ⟨a, g', hA⟩ := hdA
      rw [discB_desA E t σE v0 cc Jf th0 hA] at hD
      obtain rfl := pure_ne hD
      have hd2 := hd
      rw [hA.1, disclosed_desig] at hd2
      simp only [List.cons.injEq] at hd2
      obtain ⟨h1, h2⟩ := hd2
      subst h2; subst h1
      exact Or.inl ⟨rfl, hA, rfl⟩
    · by_cases hfc : (y :: r).length = t + 1 ∧ chainOut (ejAt E Jf) (y :: r) ≠ none
      · unfold discB at hD
        rw [if_neg (not_not.2 hoff), if_pos rfl, dif_neg hdA, if_pos hfc] at hD
        split_ifs at hD
        · obtain rfl := pure_ne hD
          rw [disclosed_empty] at hd; exact absurd hd.symm hne1
        · obtain rfl := pure_ne hD
          rw [disclosed_all_eq] at hd
          have := congrArg List.length hd
          rw [hfc.1] at this; simp at this; omega
      · by_cases hr : Revealed (y :: r)
        · unfold discB at hD
          rw [if_neg (not_not.2 hoff), if_pos rfl, dif_neg hdA, if_neg hfc, dif_pos hr] at hD
          rcases revRule_support E v0 th0 hD with rfl | rfl
          · exact (hall _ rfl hd hr).elim
          · rw [disclosed_empty] at hd; exact absurd hd.symm hne1
        · unfold discB at hD
          rw [if_neg (not_not.2 hoff), if_pos rfl, dif_neg hdA, if_neg hfc, dif_neg hr] at hD
          exact harg (pure_ne hD) hr (fun h => hfc ⟨h.2.1, h.2.2⟩)
  · by_cases hm : ∃ a s, y :: r = [a, (revE, s)]
    · unfold discB at hD
      rw [if_neg (not_not.2 hoff), if_neg ht, dif_pos hm] at hD
      obtain ⟨a, s, hm'⟩ := hm
      rcases mixD_support hD with rfl | rfl
      · rw [disclosed_empty] at hd; exact absurd hd.symm hne1
      · rw [hm'] at hd hS
        rw [disclosed_two'] at hd
        simp only [Finset.mem_singleton, if_true] at hd
        have hrv : Revealed ([a] ++ [(revE, s)]) := revealed_of_revE hS
        exact absurd (hd ▸ hrv) hnr
    · by_cases hr : Revealed (y :: r)
      · unfold discB at hD
        rw [if_neg (not_not.2 hoff), if_neg ht, dif_neg hm, dif_pos hr] at hD
        rcases revRule_support E v0 th0 hD with rfl | rfl
        · exact (hall _ rfl hd hr).elim
        · rw [disclosed_empty] at hd; exact absurd hd.symm hne1
      · unfold discB at hD
        rw [if_neg (not_not.2 hoff), if_neg ht, dif_neg hm, dif_neg hr] at hD
        exact harg (pure_ne hD) hr (fun h => ht h.1)

end Bnd

end SelectiveDisclosure


/-! Bounded support: the receiver belief at a non-revealed partial off-path set `x' :: g`
(`2 ≤ |x' :: g| ≤ N`) is the point mass on the consistent state with the lowest full-information
payoff. The first class is the designated one of type `N` (kind A) or a disclosure deviation after
the revealing experiment (kind B). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem code_eq_of_revE {θ : Θ} {s : ℕ} (h : (revE : Experiment Θ) θ s ≠ 0) : s = code θ :=
  revE_ne h

theorem nextB_some_zero_of_last {t : ℕ} {pre : Hist Θ} {y : Experiment Θ × ℕ} {θ : Θ}
    (hpre : OffHead σE pre) (hpne : pre ≠ [])
    (hy : y.1 θ y.2 ≠ 0) (hrev : y.1 ≠ revE)
    (hnc : ¬ (t = N ∧ chainOut (ejAt E Jf) (pre ++ [y]) ≠ none)) :
    nextB E N σE Jf t pre (some y.1) = 0 := by
  by_cases ht : t = N
  · subst ht
    by_cases hc : chainOut (ejAt E Jf) pre = none
    · by_cases hr : Revealed pre
      · rw [nextB_N_rev E t σE Jf hpre hc hr]; simp [PMF.pure_apply]
      · rw [nextB_N_ej E t σE Jf hpre hc hr, PMF.pure_apply]
        rw [if_neg]
        intro he
        have he' : y.1 = ejAt E Jf pre := Option.some.inj he
        apply hnc
        refine ⟨rfl, ?_⟩
        obtain ⟨y1, y2⟩ := y
        simp only at he'
        subst he'
        rw [chainOut_snoc_ejAt E Jf hpne y2]; simp
    · rw [nextB_chain E t σE Jf hpre hc, PMF.pure_apply]
      rw [if_neg]
      intro he
      have he' : y.1 = unifE := Option.some.inj he
      have hy2 : y.2 = 0 := by
        by_contra h0; apply hy; rw [he']; simp [unifE, PMF.pure_apply, h0]
      apply hnc
      refine ⟨rfl, ?_⟩
      obtain ⟨y1, y2⟩ := y
      simp only at he' hy2
      subst he' hy2
      rw [chainOut_snoc_unif]; exact hc
  · by_cases hr : Revealed pre
    · rw [nextB_t_rev E N σE Jf ht hpre hr]; simp [PMF.pure_apply]
    · rw [nextB_t_nr E N σE Jf ht hpre hr, PMF.pure_apply]
      rw [if_neg]
      intro he; exact hrev (Option.some.inj he)

section Partial

variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hlen : g.length + 1 ≤ N) (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)

/-- the designated history -/
noncomputable def hsA (x' : Experiment Θ × ℕ) (g : Hist Θ) : Hist Θ :=
  x' :: (g ++ [(revE, code (thG E (x' :: g)))])

theorem hsA_eq (x' : Experiment Θ × ℕ) (g : Hist Θ) :
    hsA E x' g = (x' :: g) ++ [(revE, code (thG E (x' :: g)))] := rfl

include hS in
theorem St_hsA_nonempty : (St (hsA E x' g)).Nonempty := by
  refine ⟨thG E (x' :: g), mem_St.2 fun y hy => ?_⟩
  rw [hsA_eq, List.mem_append] at hy
  rcases hy with hy | hy
  · exact mem_St.1 (thG_spec E hS).1 y hy
  · simp only [List.mem_singleton] at hy; subst hy; simp [revE, PMF.pure_apply]

include hS in
theorem hsA_revealed : Revealed (hsA E x' g) := by
  rw [hsA_eq]; exact revealed_of_revE (by rw [← hsA_eq]; exact St_hsA_nonempty E hS)

include hx hnr in
theorem prefDevs_hsA :
    prefDevs (sigB E N σE v0 cc Jf th0) N (hsA E x' g) =
      prefDevs (sigB E N σE v0 cc Jf th0) N (x' :: g) ++
        [((x' :: g).length, SAct.exp revE (code (thG E (x' :: g))))] := by
  rw [hsA_eq, prefDevs_snoc _ _ _ (List.cons_ne_nil _ _)]
  rw [if_pos]
  exact nextB_N_revE E N σE Jf (offHead_cons σE hx g) hnr

include hx hS in
theorem stopDevs_hsA :
    stopDevs (sigB E N σE v0 cc Jf th0) N (hsA E x' g) = [] := by
  unfold stopDevs
  rw [if_neg]
  rintro ⟨-, h0⟩
  have hoff : OffHead σE (hsA E x' g) := offHead_cons σE hx _
  have hc : chainOut (ejAt E Jf) (hsA E x' g) = none := by
    rw [hsA_eq]; exact chainOut_snoc_revE E Jf _ _
  have := nextB_N_rev E N σE Jf hoff hc (hsA_revealed E hS)
  change nextB E N σE Jf N (hsA E x' g) none = 0 at h0
  rw [this] at h0
  simp [PMF.pure_apply] at h0

include hx hg hnr hS in
/-- kind B: the designated disclosure is a deviation -/
theorem discB_hsA_zero (hB : ¬ v0 x' < E.uState (thG E (x' :: g))) :
    discB E N σE v0 cc Jf th0 N (hsA E x' g) (Finset.Icc 1 g.length) = 0 := by
  have hoff : OffHead σE (hsA E x' g) := offHead_cons σE hx _
  have hc : chainOut (ejAt E Jf) (hsA E x' g) = none := by
    rw [hsA_eq]; exact chainOut_snoc_revE E Jf _ _
  have hnd : ¬ ∃ a g', DesA E N σE v0 (hsA E x' g) a g' := by
    rintro ⟨a, g', hA⟩
    have := hA.1
    unfold hsA at this
    simp only [List.cons.injEq] at this
    obtain ⟨rfl, h2⟩ := this
    have := (List.append_inj' h2 (by simp)).1
    subst this
    exact hB hA.2.2.2.2.2
  have hr := hsA_revealed E hS
  unfold discB
  rw [if_neg (not_not.2 hoff), if_pos rfl, dif_neg hnd, if_neg (fun h => h.2 hc), dif_pos hr]
  by_contra h0
  rcases revRule_support E v0 th0 h0 with h1 | h1
  · have : g.length + 1 ∈ Finset.Icc 1 g.length := by
      rw [h1]; simp [hsA]
    simp at this
  · have : 1 ∈ Finset.Icc 1 g.length := by
      simp only [Finset.mem_Icc, le_refl, true_and]; exact List.length_pos_iff.2 hg
    rw [h1] at this; simp at this

include hx hg hnr hS hlen in
/-- kind A: the designated disclosure is prescribed -/
theorem discB_hsA_one (hA : v0 x' < E.uState (thG E (x' :: g))) :
    discB E N σE v0 cc Jf th0 N (hsA E x' g) (Finset.Icc 1 g.length) = 1 := by
  rw [discB_desA E N σE v0 cc Jf th0 (hs := hsA E x' g) (x' := x') (g := g) ⟨rfl, hg, hx, hnr, hlen, hA⟩]
  simp [PMF.pure_apply]

end Partial

end Bnd

end SelectiveDisclosure


/-! Bounded support: the first class at a non-revealed partial off-path set, and the receiver's
belief there. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem RtB_partial {h : Hist Θ} (h1 : h.length ≠ 1) (h2 : h.length ≠ N + 1) :
    RtB E N v0 h = E.uState (thG E h) := by
  unfold RtB; rw [if_neg h1, if_neg h2]

section Partial

variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hlen : g.length + 1 ≤ N) (hnr : ¬ Revealed (x' :: g))

include hx hg hlen hnr in
/-- the competitors of the designated class with a prescribed disclosure and no stopping
deviation -/
theorem competitor_A {p : PMF ℕ} {P : Play Θ} (hP : P ∈ recvInfo p (x' :: g))
    (hd0 : nDisc (devs (sigB E N σE v0 cc Jf th0) P) = 0)
    (hs0 : nStop (devs (sigB E N σE v0 cc Jf th0) P) = 0) :
    P.θ = thG E (x' :: g) ∨ (exh P.t (devs (sigB E N σE v0 cc Jf th0) P) = 1 ∧
      fl revE P.t (devs (sigB E N σE v0 cc Jf th0) P) = 1) := by
  obtain ⟨hF, hd⟩ := hP
  rw [devs_eq] at hd0 hs0
  have hDisc := disclose_ne_of_nDisc hd0
  have hSs : (St P.hs).Nonempty := ⟨P.θ, mem_St.2 hF.2.2.2.1⟩
  rcases presc_partial E N σE v0 cc Jf th0 hg hlen hnr hSs hd hDisc with ⟨ht, hA, hD⟩ |
    ⟨hD, hnrs, hnfc, hgt⟩
  · left
    have hmem : (revE, code (thG E (x' :: g))) ∈ P.hs := by rw [hA.1]; simp
    have := hF.2.2.2.1 _ hmem
    exact code_inj (code_eq_of_revE this).symm
  · right
    have hns : nStop (stopDevs (sigB E N σE v0 cc Jf th0) P.t P.hs) = 0 := by
      rwa [nStop_devsQ] at hs0
    obtain ⟨r, hr⟩ : ∃ r, P.hs = x' :: r := by
      cases hh : P.hs with
      | nil => exact absurd hh hF.2.1
      | cons y r =>
        rw [hh] at hd; simp only [disclosed, List.cons.injEq] at hd; exact ⟨r, by rw [hd.1]⟩
    have hoff : OffHead σE P.hs := hr ▸ offHead_cons σE hx r
    have hfull : P.hs.length = P.t + 1 := by
      have h1 := stopDevs_nil_of_nStop hns
      have h2 : (sigB E N σE v0 cc Jf th0).next P.t P.hs none = 0 :=
        nextB_none_nr E N σE Jf P.t hoff hnrs
      have h3 := hF.2.2.1
      by_contra hc
      exact h1 ⟨by omega, h2⟩
    have hl2 : 2 ≤ P.hs.length := by
      have h1 := disclosed_length_le P.hs P.D
      rw [hd] at h1
      have h2 := List.length_pos_iff.2 hg
      simp only [List.length_cons] at h1; omega
    have hne : P.hs ≠ [] := hF.2.1
    set pre := P.hs.dropLast with hpre
    set y := P.hs.getLast hne with hy
    have hsplit : P.hs = pre ++ [y] := (List.dropLast_append_getLast hne).symm
    have hpl : pre.length = P.t := by
      rw [hpre, List.length_dropLast]; omega
    have ht1 : 1 ≤ P.t := by omega
    have hpne : pre ≠ [] := by intro h0; rw [h0] at hpl; simp at hpl; omega
    have hpoff : OffHead σE pre := by
      obtain ⟨z, r', hz⟩ := List.exists_cons_of_ne_nil hpne
      have : z = x' := by
        have h1 := hsplit; rw [hr, hz] at h1; simp only [List.cons_append, List.cons.injEq] at h1
        exact h1.1.symm
      rw [hz, this]; exact offHead_cons σE hx r'
    have hyθ : y.1 P.θ y.2 ≠ 0 := hF.2.2.2.1 y (by rw [hsplit]; simp)
    have hyrev : y.1 ≠ revE := by
      intro he
      apply hnrs
      rw [hsplit]
      obtain ⟨y1, y2⟩ := y
      simp only at he; subst he
      exact revealed_of_revE (by rw [← hsplit]; exact hSs)
    have hnc : ¬ (P.t = N ∧ chainOut (ejAt E Jf) (pre ++ [y]) ≠ none) := by
      rintro ⟨h1, h2⟩
      exact hnfc ⟨h1, by rw [hfull, h1], by rw [hsplit]; exact h2⟩
    have hnext : (sigB E N σE v0 cc Jf th0).next P.t pre (some y.1) = 0 :=
      nextB_some_zero_of_last E N σE Jf hpoff hpne hyθ hyrev hnc
    have hdevs : devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D =
        prefDevs (sigB E N σE v0 cc Jf th0) P.t pre ++
          ((P.t, SAct.exp y.1 y.2) :: (stopDevs (sigB E N σE v0 cc Jf th0) P.t P.hs ++
            discDevs (sigB E N σE v0 cc Jf th0) P.t P.hs P.D)) := by
      unfold devsQ
      rw [hsplit, prefDevs_snoc _ _ _ hpne, if_pos hnext, hpl, ← hsplit]
      simp
    have hmem : (P.t, SAct.exp y.1 y.2) ∈ devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D := by
      rw [hdevs]; simp
    have hexh : exh P.t (devs (sigB E N σE v0 cc Jf th0) P) = 1 := by
      unfold exh; rw [if_pos ⟨ht1, y.1, y.2, by rw [devs_eq]; exact hmem⟩]
    refine ⟨hexh, ?_⟩
    have hfirst : firstExp P.t (devs (sigB E N σE v0 cc Jf th0) P) = some y.1 := by
      rw [devs_eq, hdevs, firstExp_append_none _ _ _ (firstExp_none _ _ fun e he => by
        have := prefDevs_pos _ _ pre e he; omega), firstExp_cons_self]
    unfold fl
    rw [if_pos ⟨hexh, by rw [hfirst]; exact fun h => hyrev (Option.some.inj h)⟩]

include hx hg hlen hnr in
/-- kind B sets are never reached by a prescribed disclosure -/
theorem no_presc_B (hB : ¬ v0 x' < E.uState (thG E (x' :: g))) {p : PMF ℕ} {P : Play Θ}
    (hP : P ∈ recvInfo p (x' :: g)) : nDisc (devs (sigB E N σE v0 cc Jf th0) P) ≠ 0 := by
  intro hd0
  obtain ⟨hF, hd⟩ := hP
  rw [devs_eq] at hd0
  have hDisc := disclose_ne_of_nDisc hd0
  have hSs : (St P.hs).Nonempty := ⟨P.θ, mem_St.2 hF.2.2.2.1⟩
  rcases presc_partial E N σE v0 cc Jf th0 hg hlen hnr hSs hd hDisc with ⟨ht, hA, hD⟩ |
    ⟨hD, hnrs, hnfc, hgt⟩
  · exact hB hA.2.2.2.2.2
  · rw [RtB_partial E N v0 (by simpa using hg) (by simp; omega)] at hgt
    exact hB hgt

end Partial

end Bnd

end SelectiveDisclosure


/-! Bounded support: **the belief at a non-revealed partial off-path set** is the point mass on
the consistent state with the lowest full-information payoff. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

section Partial

variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hlen : g.length + 1 ≤ N) (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)

include hx hnr hS in
theorem devs_hsA :
    devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length) =
      prefDevs (sigB E N σE v0 cc Jf th0) N (x' :: g) ++
        [((x' :: g).length, SAct.exp revE (code (thG E (x' :: g))))] ++
        discDevs (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length) := by
  unfold devsQ
  rw [prefDevs_hsA E N σE v0 cc Jf th0 hx hnr, stopDevs_hsA E N σE v0 cc Jf th0 hx hS,
    List.append_nil]

include hx hg hlen hnr hS in
theorem fl_hsA :
    fl revE N (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) = 0 := by
  rw [devs_hsA E N σE v0 cc Jf th0 hx hnr hS]
  set c := code (thG E (x' :: g))
  set s1 := prefDevs (sigB E N σE v0 cc Jf th0) N (x' :: g)
  set s2 := discDevs (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)
  have hs2 : ∀ e ∈ s2, ∀ σ o, e.2 ≠ SAct.exp σ o := by
    intro e he σ o
    simp only [s2, discDevs] at he
    split_ifs at he
    · simp only [List.mem_singleton] at he; subst he; simp
    · simp at he
  have hfirst : firstExp N (s1 ++ [((x' :: g).length, SAct.exp revE c)] ++ s2) =
      firstExp N (((x' :: g).length, SAct.exp revE c) :: s2) := by
    rw [List.append_assoc, firstExp_append_none _ _ _ (firstExp_none _ _ fun e he => by
      have := prefDevs_pos _ _ (x' :: g) e he
      simp only [List.length_cons] at this ⊢; omega)]
    rfl
  unfold fl
  rw [if_neg]
  rintro ⟨hex, hne⟩
  rw [hfirst] at hne
  by_cases hN : (x' :: g).length = N
  · rw [← hN, firstExp_cons_self] at hne; exact hne rfl
  · -- no slot-`N` experiment entry at all
    unfold exh at hex
    split_ifs at hex with hc
    obtain ⟨-, σ, o, hm⟩ := hc
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | hm
    · have := prefDevs_pos _ _ (x' :: g) _ hm
      simp only [List.length_cons] at this hN; omega
    · simp only [Prod.mk.injEq] at hm; exact hN hm.1.symm
    · exact hs2 _ hm σ o rfl

include hx hg hnr hS in
theorem desTail_hsA (hB : ¬ v0 x' < E.uState (thG E (x' :: g))) :
    desTail revE (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) =
      some (code (thG E (x' :: g))) := by
  rw [devs_hsA E N σE v0 cc Jf th0 hx hnr hS]
  have h0 := discB_hsA_zero E N σE v0 cc Jf th0 hx hg hnr hS hB
  have h0' : (sigB E N σE v0 cc Jf th0).disclose N (hsA E x' g) (Finset.Icc 1 g.length) = 0 := h0
  unfold discDevs
  rw [if_pos h0']
  unfold desTail
  simp

theorem rkO_code (θ : Θ) : rkO E (code θ) = uRank E θ := by
  unfold rkO; rw [decode_code]

include hx hg hlen hnr in
/-- **Beliefs at partial off-path sets.** -/
theorem recvBelief_partial {p : PMF ℕ} (hpN : p N ≠ 0) (hne : (recvInfo p (x' :: g)).Nonempty)
    (θ : Θ) :
    recvBelief (genLex E p (sigB E N σE v0 cc Jf th0) (rank revE (rkO E) N)).nu p (x' :: g) θ =
      if θ = thG E (x' :: g) then 1 else 0 := by
  set L := genLex E p (sigB E N σE v0 cc Jf th0) (rank revE (rkO E) N) with hL
  have hS : (St (x' :: g)).Nonempty := St_nonempty_of_recv hne
  set θg := thG E (x' :: g) with hθg
  have hθgS := (thG_spec E hS).1
  set Q : Play Θ := ⟨θg, N, hsA E x' g, Finset.Icc 1 g.length⟩ with hQdef
  have hQ : Q ∈ recvInfo p (x' :: g) := by
    refine ⟨⟨hpN, by simp [Q, hsA], ?_, ?_, ?_⟩, ?_⟩
    · simp [Q, hsA]; omega
    · intro y hy
      simp only [Q] at hy
      rw [hsA_eq, List.mem_append] at hy
      rcases hy with hy | hy
      · exact mem_St.1 hθgS y hy
      · simp only [List.mem_singleton] at hy; subst hy; simp [revE, PMF.pure_apply, Q, θg]
    · intro i hi
      simp [Q, hsA] at hi ⊢
      omega
    · show disclosed (hsA E x' g) (Finset.Icc 1 g.length) = x' :: g
      exact disclosed_desig _ _ _
  have hB : (recvInfo p (x' :: g) ∩ feasibleSet p).Nonempty := ⟨Q, hQ, hQ.1⟩
  obtain ⟨P0, hP0, hP0k⟩ := L.key_mem _ hB
  refine InfraR.LexData.recvBelief_single L (x' :: g) (L.key _ hB) ⟨P0, hP0.1, hP0k⟩
    (fun P hP => L.key_le _ hB ⟨hP, hP.1⟩) θg ?_ θ
  intro P hP hPk
  have hle : L.κ P ≤ L.κ Q := hPk ▸ L.key_le _ hB ⟨hQ, hQ.1⟩
  change key revE (rkO E) N P.t (devs (sigB E N σE v0 cc Jf th0) P) ≤
    key revE (rkO E) N N (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) at hle
  have hPS : P.θ ∈ St (x' :: g) := by
    rw [← hP.2]; exact St_disclosed P.hs P.D (mem_St.2 hP.1.2.2.2.1)
  by_cases hA : v0 x' < E.uState θg
  · -- kind A
    have hD1 := discB_hsA_one E N σE v0 cc Jf th0 hx hg hlen hnr hS hA
    have hdA : nDisc (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) = 0 :=
      nDisc_devsQ_of' _ _ _ _ (by change discB E N σE v0 cc Jf th0 N _ _ ≠ 0; rw [hD1]; simp)
    have hsA0 : nStop (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) = 0 := by
      rw [nStop_devsQ, stopDevs_hsA E N σE v0 cc Jf th0 hx hS]; rfl
    have h1 : nDisc (devs (sigB E N σE v0 cc Jf th0) P) = 0 := by
      have := key_le_nDisc revE (rkO E) N hle; omega
    have hdd : dd revE (devs (sigB E N σE v0 cc Jf th0) P) = dd revE (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) := by
      rw [dd_of_nDisc revE h1, dd_of_nDisc revE hdA]
    have hct : cth revE (rkO E) (devs (sigB E N σE v0 cc Jf th0) P) =
        cth revE (rkO E) (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) := by
      rw [cth_of_dd revE (rkO E) (dd_of_nDisc revE h1), cth_of_dd revE (rkO E) (dd_of_nDisc revE hdA)]
    have h2 : nStop (devs (sigB E N σE v0 cc Jf th0) P) = 0 := by
      have := key_le_nStop revE (rkO E) N hle (by rw [h1, hdA]) hdd hct; omega
    rcases competitor_A E N σE v0 cc Jf th0 hx hg hlen hnr hP h1 h2 with h | ⟨he, hf⟩
    · exact h
    · exfalso
      have he' := key_le_exh revE (rkO E) N hle (by rw [h1, hdA]) hdd hct (by rw [h2, hsA0])
      have heA : exh N (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) = 1 :=
        le_antisymm (exh_le_one _ _) (he ▸ he')
      have hf' := key_le_fl revE (rkO E) N hle (by rw [h1, hdA]) hdd hct (by rw [h2, hsA0])
        (by rw [he, heA])
      rw [hf, fl_hsA E N σE v0 cc Jf th0 hx hg hlen hnr hS] at hf'
      omega
  · -- kind B
    have hdes := desTail_hsA E N σE v0 cc Jf th0 hx hg hnr hS hA
    have hdB : nDisc (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) = 1 := by
      rw [devs_hsA E N σE v0 cc Jf th0 hx hnr hS]
      have h0' : (sigB E N σE v0 cc Jf th0).disclose N (hsA E x' g) (Finset.Icc 1 g.length) = 0 :=
        discB_hsA_zero E N σE v0 cc Jf th0 hx hg hnr hS hA
      unfold discDevs
      rw [if_pos h0', nDisc_append, nDisc_append, nDisc_prefDevs']
      simp only [nDisc, zero_add]; rfl
    have hddB : dd revE (devsQ (sigB E N σE v0 cc Jf th0) N (hsA E x' g) (Finset.Icc 1 g.length)) = 0 := by
      unfold dd; rw [hdes]; simp
    have h1 : nDisc (devs (sigB E N σE v0 cc Jf th0) P) = 1 := by
      have a := key_le_nDisc revE (rkO E) N hle
      have b := no_presc_B E N σE v0 cc Jf th0 hx hg hlen hnr hA hP
      have c := nDisc_devsQ_le (sigB E N σE v0 cc Jf th0) P.t P.hs P.D
      rw [devs_eq] at a b ⊢; omega
    have h2 : dd revE (devs (sigB E N σE v0 cc Jf th0) P) = 0 := by
      have := key_le_dd revE (rkO E) N hle (by rw [h1, hdB]); omega
    obtain ⟨o, ho⟩ := dd_zero revE h2
    have h3 := key_le_cth revE (rkO E) N hle (by rw [h1, hdB]) (by rw [h2, hddB])
    rw [cth_of_desTail revE (rkO E) ho, cth_of_desTail revE (rkO E) hdes, rkO_code] at h3
    obtain ⟨k, hk⟩ := desTail_some revE ho
    rw [devs_eq] at hk
    have hmem := exp_mem_devsQ hk
    have ho' : o = code P.θ := code_eq_of_revE (hP.1.2.2.2.1 _ hmem)
    rw [ho', rkO_code] at h3
    have h4 := (thG_spec E hS).2 P.θ hPS
    exact uRank_inj E (le_antisymm h3 h4)

end Partial

end Bnd

end SelectiveDisclosure


/-! Bounded support: the receiver strategy and the receiver's values at off-path sets. Off the
path every set gets exactly its designed value `RtB`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]

section Recv

variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)

open Classical in
/-- the receiver strategy, given receiver beliefs `μ`: best reply at the on-path heads and at
full-length off-path sets, worst reply elsewhere, `lx` at off-path heads -/
noncomputable def alphaB (μ : Hist Θ → Θ → ℝ) : ReceiverStrategy Θ A := fun h =>
  match h with
  | [] => PMF.pure (worstU E (μ h))
  | x :: r =>
    if x.1 = σE then (if r = [] then PMF.pure (bestU E (μ h)) else PMF.pure (worstU E (μ h)))
    else if r = [] then lx x
    else if r.length = N then PMF.pure (bestU E (μ h)) else PMF.pure (worstU E (μ h))

theorem alphaB_opt (μ : Hist Θ → Θ → ℝ) (h : Hist Θ)
    (hx : ∀ x, h = [x] → x.1 ≠ σE → ∀ a, lx x a ≠ 0 → a ∈ E.Astar (μ h)) (a : A)
    (ha : alphaB E N σE lx μ h a ≠ 0) : a ∈ E.Astar (μ h) := by
  cases h with
  | nil => simp only [alphaB] at ha; rw [pure_ne ha]; exact worstU_mem E _
  | cons x r =>
    simp only [alphaB] at ha
    split_ifs at ha with h1 h2 h3 h4
    · rw [pure_ne ha]; exact bestU_mem E _
    · rw [pure_ne ha]; exact worstU_mem E _
    · subst h3; exact hx x rfl h1 a ha
    · rw [pure_ne ha]; exact bestU_mem E _
    · rw [pure_ne ha]; exact worstU_mem E _

end Recv

variable (E : Environment Θ A) (p : PMF ℕ) (N : ℕ) (σE : Experiment Θ)
  (lx : Experiment Θ × ℕ → PMF A) (cc : Experiment Θ × ℕ → Θ → ℝ)
  (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- the sender strategy -/
noncomputable abbrev GB : SenderStrategy Θ := sigB E N σE (v0L E lx) cc Jf th0

/-- the CPS -/
noncomputable abbrev νB : ConditionalLaw (Play Θ) :=
  (genLex E p (GB E N σE lx cc Jf th0) (rank revE (rkO E) N)).nu

/-- the receiver strategy -/
noncomputable abbrev αB : ReceiverStrategy Θ A :=
  alphaB E N σE lx (recvBelief (νB E p N σE lx cc Jf th0) p)

theorem νB_cps : IsCPS p (νB E p N σE lx cc Jf th0) :=
  (genLex E p (GB E N σE lx cc Jf th0) (rank revE (rkO E) N)).isCPS

theorem suppIn_recvB {h : Hist Θ} (hne : (recvInfo p h).Nonempty) :
    SuppIn (St h) (recvBelief (νB E p N σE lx cc Jf th0) p h) := by
  obtain ⟨h1, h2⟩ := Infra.recvBelief_simplex_support p _ (νB_cps E p N σE lx cc Jf th0) h hne
  exact ⟨h1, fun θ hθ => mem_St.2 (h2 θ hθ)⟩

theorem recv_length_le (hmax : ∀ t, N < t → p t = 0) {h : Hist Θ} (hne : (recvInfo p h).Nonempty) :
    h.length ≤ N + 1 := by
  obtain ⟨P, hF, hd⟩ := hne
  have h1 := disclosed_length_le P.hs P.D
  rw [hd] at h1
  have h2 := hF.2.2.1
  have : P.t ≤ N := by
    by_contra hc; exact hF.1 (hmax _ (by omega))
  omega

theorem RB_head {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) :
    recvValue E (αB E p N σE lx cc Jf th0) [x'] = v0L E lx x' := by
  unfold recvValue v0L
  simp only [αB, alphaB, if_neg hx, if_true]

theorem RB_on_head {x : Experiment Θ × ℕ} (hx : x.1 = σE) (hne : (recvInfo p [x]).Nonempty) :
    recvValue E (αB E p N σE lx cc Jf th0) [x] = E.uBar (naiveBelief E [x]) := by
  rw [recvValue_pure E _ [x] (bestU E (naiveBelief E [x])), us_bestU]
  simp only [αB, alphaB, if_pos hx, if_true]
  congr 2
  funext θ
  exact (sigB_onHead E N σE (v0L E lx) cc Jf th0).recvBelief_on p hx hne θ

theorem pi_single_eq (θs : Θ) : (fun θ : Θ => if θ = θs then (1 : ℝ) else 0) = Pi.single θs 1 := by
  funext θ; by_cases h : θ = θs <;> simp [h, Pi.single_apply]

/-- **Off-path values.** Every reached off-path set gets its designed value. -/
theorem RB_off (hA1 : E.Assumption1) (hpN : p N ≠ 0) (hmax : ∀ t, N < t → p t = 0)
    {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {r : Hist Θ} (hne : (recvInfo p (x' :: r)).Nonempty) :
    recvValue E (αB E p N σE lx cc Jf th0) (x' :: r) = RtB E N (v0L E lx) (x' :: r) := by
  have hlen := recv_length_le p N hmax hne
  by_cases hr : r = []
  · subst hr
    rw [RB_head E p N σE lx cc Jf th0 hx]
    simp [RtB, vOf]
  by_cases hf : r.length = N
  · rw [recvValue_pure E _ _ (bestU E (naiveBelief E (x' :: r))), us_bestU]
    · unfold RtB
      rw [if_neg (by simpa using hr), if_pos (by simp [hf])]
    · simp only [αB, alphaB, if_neg hx, if_neg hr, if_pos hf]
      congr 2
      funext θ
      exact recvBelief_full E p _ _ hmax (by simp [hf]) hne θ
  · have hl1 : (x' :: r).length ≠ 1 := by simpa using hr
    have hlN : (x' :: r).length ≠ N + 1 := by simp; omega
    rw [RtB_partial E N _ hl1 hlN]
    have hS : (St (x' :: r)).Nonempty := St_nonempty_of_recv hne
    have hbel : recvBelief (νB E p N σE lx cc Jf th0) p (x' :: r) = Pi.single (thG E (x' :: r)) 1 := by
      by_cases hrv : Revealed (x' :: r)
      · obtain ⟨θ, hθ⟩ := hrv
        rw [thG_of_single E hθ]
        have := suppIn_recvB E p N σE lx cc Jf th0 hne
        rw [hθ] at this
        exact simplex_single this
      · funext θ
        rw [recvBelief_partial E N σE (v0L E lx) cc Jf th0 hx hr (by simp at hlen; omega) hrv hpN hne θ,
          ← pi_single_eq]
    rw [recvValue_pure E _ _ (worstU E (recvBelief (νB E p N σE lx cc Jf th0) p (x' :: r))),
      us_worstU, hbel, uLow_single E hA1]
    simp only [αB, alphaB, if_neg hx, if_neg hr, if_neg hf]

end Bnd

end SelectiveDisclosure


/-! Bounded support: the plays reaching a non-revealed off-path head set `[x']` with no deviation
after the initial experiment. Type `0` stops, types `1 ≤ t < N` run the revealing experiment and
conceal, type `N` runs the recommendation experiment, receives the recommendation to conceal and
fills its budget with uninformative experiments. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem disc_single_one' (G : SenderStrategy Θ) (hwf : WellFormed G) (t : ℕ)
    (x : Experiment Θ × ℕ) : G.disclose t [x] ∅ = 1 := by
  rw [PMF.apply_eq_one_iff]
  ext D
  simp only [PMF.mem_support_iff, Set.mem_singleton_iff]
  constructor
  · intro hD
    have := hwf t [x] D hD
    simp only [List.length_singleton, Nat.sub_self] at this
    ext i; simp only [Finset.notMem_empty, iff_false]
    intro hi; have := this hi; simp at this <;> omega
  · rintro rfl
    intro h0
    have hs : ∑' D, G.disclose t [x] D = 1 := PMF.tsum_coe _
    rw [ENNReal.tsum_eq_zero.2] at hs
    · exact zero_ne_one hs
    · intro D
      by_contra hD
      have := hwf t [x] D hD
      simp only [List.length_singleton, Nat.sub_self] at this
      have hD0 : D = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi; have := this hi; simp at this <;> omega
      exact hD (hD0 ▸ h0)

/-- the concealing chain of type `N` after the off-path initial pair `x'` -/
noncomputable def cH (x' : Experiment Θ × ℕ) : Hist Θ :=
  [x', (ejAt E Jf [x'], ocode Θ (none : Option A))] ++ List.replicate (N - 1) (unifE, 0)

theorem chainOut_unifs (h : Hist Θ) (k : ℕ) :
    chainOut (ejAt E Jf) (h ++ List.replicate k (unifE, 0)) = chainOut (ejAt E Jf) h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, chainOut_snoc_unif, ih]

theorem chainOut_cH_pre (x' : Experiment Θ × ℕ) (s : ℕ) (k : ℕ) :
    chainOut (ejAt E Jf) ([x', (ejAt E Jf [x'], s)] ++ List.replicate k (unifE, 0)) = some s := by
  rw [chainOut_unifs]
  exact chainOut_snoc_ejAt E Jf (h := [x']) (by simp) s

theorem chainOut_single (x' : Experiment Θ × ℕ) : chainOut (ejAt E Jf) [x'] = none := by
  unfold chainOut
  simp only [List.reverse_singleton, chainR]
  split_ifs <;> simp_all [chainR]

theorem cH_length (hN : 1 ≤ N) (x' : Experiment Θ × ℕ) : (cH E N Jf x').length = N + 1 := by
  simp [cH]; omega

/-- along a chain, every prescribed step of type `N` is an uninformative experiment -/
theorem unifs_of_expDevs {θ : Θ} :
    ∀ (ys pre : Hist Θ), OffHead σE pre → chainOut (ejAt E Jf) pre ≠ none →
      expDevs (sigB E N σE v0 cc Jf th0) N pre ys = [] → (∀ y ∈ ys, y.1 θ y.2 ≠ 0) →
      ys = List.replicate ys.length (unifE, 0) := by
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    intro pre hoff hc hdev hpos
    simp only [expDevs, List.append_eq_nil_iff] at hdev
    obtain ⟨h1, h2⟩ := hdev
    have hy1 : y.1 = unifE := by
      by_contra hne
      have : (sigB E N σE v0 cc Jf th0).next N pre (some y.1) = 0 := by
        show nextB E N σE Jf N pre (some y.1) = 0
        rw [nextB_chain E N σE Jf hoff hc, PMF.pure_apply]
        rw [if_neg (fun h => hne (Option.some.inj h))]
      rw [if_pos this] at h1; simp at h1
    have hy2 : y.2 = 0 := by
      by_contra h0; apply hpos y (by simp); rw [hy1]; simp [unifE, PMF.pure_apply, h0]
    have hy : y = (unifE, 0) := Prod.ext hy1 hy2
    subst hy
    have hoff' : OffHead σE (pre ++ [(unifE, 0)]) := by
      obtain ⟨x', r, hr, hx⟩ := hoff
      exact ⟨x', r ++ [(unifE, 0)], by rw [hr]; simp, hx⟩
    have hc' : chainOut (ejAt E Jf) (pre ++ [(unifE, 0)]) ≠ none := by
      rw [chainOut_snoc_unif]; exact hc
    have := ih _ hoff' hc' h2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons, List.replicate_succ, ← this]

end Bnd

end SelectiveDisclosure


/-! Bounded support: classification of the plays of the first class at a non-revealed off-path
head set `[x']`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem D_empty_of_disclosed {y : Experiment Θ × ℕ} {r : Hist Θ} {D : Finset ℕ}
    (hd : disclosed (y :: r) D = [y]) (hD : D ⊆ Finset.Icc 1 r.length) : D = ∅ := by
  ext i
  simp only [Finset.notMem_empty, iff_false]
  intro hi
  have hi' := hD hi
  simp only [Finset.mem_Icc] at hi'
  have hmem : (r[i - 1]'(by omega), i) ∈ (r.zipIdx 1).filter (fun z => decide (z.2 ∈ D)) := by
    rw [List.mem_filter]
    refine ⟨?_, by simpa using hi⟩
    rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
    refine ⟨hi'.1, ?_⟩
    simp only [List.getElem?_eq_getElem (show i - 1 < r.length by omega)]
  simp only [disclosed, List.cons.injEq, true_and, List.map_eq_nil_iff] at hd
  rw [hd] at hmem; simp at hmem

theorem init_offB {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) :
    (sigB E N σE v0 cc Jf th0).init x'.1 = 0 := by
  simp [sigB, PMF.pure_apply, hx]

theorem ejAt_support {h : Hist Θ} {θ : Θ} {s : ℕ} (hs : ejAt E Jf h θ s ≠ 0) :
    ∃ o : Option A, s = ocode Θ o := by
  unfold ejAt ejE at hs
  rw [← PMF.mem_support_iff, PMF.support_map] at hs
  obtain ⟨o, -, ho⟩ := hs
  exact ⟨o, ho.symm⟩

theorem not_desA_of_last {hs : Hist Θ} {z : Experiment Θ × ℕ} (hz : z.1 ≠ revE)
    (hl : hs.getLast? = some z) : ¬ ∃ a g, DesA E N σE v0 hs a g := by
  rintro ⟨a, g, hA⟩
  rw [hA.1] at hl
  simp only [List.getLast?_cons, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, Option.getD_some, Option.some.injEq] at hl
  rw [← hl] at hz; exact hz rfl

variable {E N σE v0 cc Jf th0} in
/-- **Classification of the head class.** -/
theorem classify_headB (hN : 1 ≤ N) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE)
    (hnr : ¬ Revealed [x']) {θ : Θ} {p : PMF ℕ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ}
    (hF : Feas0 p t hs D) (htN : t ≤ N) (hd : disclosed hs D = [x'])
    (hdev : devsQ (sigB E N σE v0 cc Jf th0) t hs D = [(0, SAct.exp x'.1 x'.2)])
    (hpos : ∀ y ∈ hs, y.1 θ y.2 ≠ 0) :
    (t = 0 ∧ hs = [x'] ∧ D = ∅) ∨ (1 ≤ t ∧ t ≠ N ∧ hs = [x', (revE, code θ)] ∧ D = ∅) ∨
      (t = N ∧ hs = cH E N Jf x' ∧ D = ∅) := by
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => exact absurd rfl hF.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : y = x' := by simp only [disclosed, List.cons.injEq] at hd; exact hd.1
  subst hy
  set G := sigB E N σE v0 cc Jf th0 with hG
  have hD0 : D = ∅ := D_empty_of_disclosed hd (by simpa using hF.2.2.2)
  subst hD0
  have hdev' := hdev
  have hi0 : G.init y.1 = 0 := init_offB E N σE v0 cc Jf th0 hx
  simp only [devsQ, prefDevs, hi0, if_true, List.singleton_append,
    List.cons_append, List.cons.injEq, true_and, List.append_eq_nil_iff] at hdev'
  obtain ⟨⟨he, hst⟩, hdd⟩ := hdev'
  have hoff : OffHead σE [y] := offHead_cons σE hx []
  cases r with
  | nil =>
    left
    refine ⟨?_, rfl, rfl⟩
    by_contra ht
    simp only [stopDevs, List.length_singleton] at hst
    rw [if_pos ⟨by omega, nextB_none_nr E N σE Jf t hoff hnr⟩] at hst
    simp at hst
  | cons z r' =>
    right
    have hlen := hF.2.2.1
    simp only [List.length_cons] at hlen
    simp only [expDevs, List.append_eq_nil_iff] at he
    obtain ⟨hz, hr'⟩ := he
    have hθy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
    by_cases ht : t = N
    · subst ht
      right
      have hc0 : chainOut (ejAt E Jf) [y] = none := chainOut_single E Jf y
      have hz1 : z.1 = ejAt E Jf [y] := by
        by_contra hne
        have : G.next t [y] (some z.1) = 0 := by
          show nextB E t σE Jf t [y] (some z.1) = 0
          rw [nextB_N_ej E t σE Jf hoff hc0 hnr, PMF.pure_apply]
          rw [if_neg (fun h => hne (Option.some.inj h))]
        rw [if_pos this] at hz; simp at hz
      obtain ⟨o, ho⟩ : ∃ o : Option A, z.2 = ocode Θ o := by
        have := hpos z (by simp); rw [hz1] at this; exact ejAt_support E Jf this
      have hzeq : z = (ejAt E Jf [y], ocode Θ o) := Prod.ext hz1 ho
      subst hzeq
      have hchain : chainOut (ejAt E Jf) [y, (ejAt E Jf [y], ocode Θ o)] ≠ none := by
        rw [show [y, (ejAt E Jf [y], ocode Θ o)] = [y] ++ [(ejAt E Jf [y], ocode Θ o)] from rfl,
          chainOut_snoc_ejAt E Jf (by simp)]; simp
      have hoff2 : OffHead σE [y, (ejAt E Jf [y], ocode Θ o)] := offHead_cons σE hx _
      have hunif := unifs_of_expDevs E t σE v0 cc Jf th0 (θ := θ) r' _ hoff2 hchain
        (by simpa using hr') (fun w hw => hpos w (by simp [hw]))
      have hhs : y :: (ejAt E Jf [y], ocode Θ o) :: r' =
          [y, (ejAt E Jf [y], ocode Θ o)] ++ List.replicate r'.length (unifE, 0) := by
        rw [← hunif]; rfl
      have hco : chainOut (ejAt E Jf) (y :: (ejAt E Jf [y], ocode Θ o) :: r') =
          some (ocode Θ o) := by rw [hhs, chainOut_cH_pre]
      -- full length
      have hfull : r'.length = t - 1 := by
        by_contra hne
        simp only [stopDevs] at hst
        rw [if_pos] at hst
        · simp at hst
        · refine ⟨by simp; omega, ?_⟩
          show nextB E t σE Jf t _ none = 0
          rw [nextB_chain E t σE Jf (offHead_cons σE hx _) (by rw [hco]; simp)]
          simp [PMF.pure_apply]
      -- the recommendation is to conceal
      have hdisc : G.disclose t (y :: (ejAt E Jf [y], ocode Θ o) :: r') ∅ ≠ 0 := by
        intro h0
        simp only [discDevs] at hdd
        rw [if_pos h0] at hdd; simp at hdd
      have hlast : (y :: (ejAt E Jf [y], ocode Θ o) :: r').getLast? =
          some (if r'.length = 0 then (ejAt E Jf [y], ocode Θ o) else (unifE, 0)) := by
        rw [hhs]
        rcases Nat.eq_zero_or_pos r'.length with h0 | h0
        · rw [h0, if_pos rfl]; simp
        · rw [if_neg (by omega)]
          obtain ⟨k, hk⟩ : ∃ k, r'.length = k + 1 := ⟨r'.length - 1, by omega⟩
          rw [hk, List.replicate_succ']
          rw [show [y, (ejAt E Jf [y], ocode Θ o)] ++ (List.replicate k (unifE, 0) ++ [(unifE, 0)]) =
            ([y, (ejAt E Jf [y], ocode Θ o)] ++ List.replicate k (unifE, 0)) ++ [(unifE, 0)] by simp]
          simp only [List.getLast?_append, List.getLast?_singleton]; rfl
      have hnd : ¬ ∃ a g, DesA E t σE v0 (y :: (ejAt E Jf [y], ocode Θ o) :: r') a g := by
        refine not_desA_of_last E t σE v0 ?_ hlast
        split_ifs
        · exact ejE_ne_revE E _ _
        · exact unifE_ne_revE E
      have ho' : o = none := by
        by_contra hon
        apply hdisc
        show discB E t σE v0 cc Jf th0 t _ ∅ = 0
        unfold discB
        rw [if_neg (not_not.2 (offHead_cons σE hx _)), if_pos rfl, dif_neg hnd,
          if_pos ⟨by simp; omega, by rw [hco]; simp⟩, hco]
        simp only [Option.getD_some, odecode_ocode]
        rw [if_neg hon, PMF.pure_apply, if_neg]
        intro he
        have : 1 ∈ Finset.Icc 1 ((y :: (ejAt E Jf [y], ocode Θ o) :: r').length - 1) := by
          simp
        rw [← he] at this; simp at this
      subst ho'
      refine ⟨rfl, ?_, rfl⟩
      rw [hhs, hfull]; rfl
    · left
      have hrv : ¬ Revealed [y] := hnr
      have hz1 : z.1 = revE := by
        by_contra hne
        have : G.next t [y] (some z.1) = 0 := by
          show nextB E N σE Jf t [y] (some z.1) = 0
          rw [nextB_t_nr E N σE Jf ht hoff hnr, PMF.pure_apply]
          rw [if_neg (fun h => hne (Option.some.inj h))]
        rw [if_pos this] at hz; simp at hz
      have hz2 : z.2 = code θ := by
        have := hpos z (by simp)
        rw [hz1] at this
        exact revE_ne this
      have hzeq : z = (revE, code θ) := Prod.ext hz1 hz2
      subst hzeq
      have hr'0 : r' = [] := by
        cases r' with
        | nil => rfl
        | cons w r'' =>
          exfalso
          simp only [List.singleton_append, List.cons_append, expDevs, List.append_eq_nil_iff] at hr'
          have : G.next t [y, (revE, code θ)] (some w.1) = 0 := by
            show nextB E N σE Jf t [y, (revE, code θ)] (some w.1) = 0
            rw [nextB_t_rev E N σE Jf ht (offHead_cons σE hx _) (revealed_rev hθy)]
            simp [PMF.pure_apply]
          have h1 := hr'.1
          simp only [List.nil_append, List.singleton_append] at h1
          rw [if_pos this] at h1; simp at h1
      subst hr'0
      exact ⟨by omega, ht, rfl, rfl⟩

end Bnd

end SelectiveDisclosure


/-! Bounded support: signatures and state-free weights of the plays of the head class. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem discB_main {t : ℕ} (ht : t ≠ N) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (s : ℕ) :
    discB E N σE v0 cc Jf th0 t [x', (revE, s)] = mixD (cc x' (decode E s)) := by
  unfold discB
  have hm : ∃ x'' s', [x', (revE, s)] = [x'', (revE, s')] := ⟨x', s, rfl⟩
  rw [if_neg (not_not.2 (offHead_cons σE hx _)), if_neg ht, dif_pos hm]
  have h := Classical.choose_spec (Classical.choose_spec hm)
  revert h
  generalize Classical.choose (Classical.choose_spec hm) = b
  generalize Classical.choose hm = a
  intro h
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
  rw [← h.1, ← h.2]

/-- forcing a signature with only initial entries changes nothing after the initial pair -/
theorem stratStep_forced0 (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 = 0) (t : ℕ) :
    ∀ (ys pre : Hist Θ), pre ≠ [] → stratStep (forced G s) t pre ys = stratStep G t pre ys := by
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    intro pre hpre
    simp only [stratStep]
    rw [forced_next_of _ _ _ _ (fun e he => by
      rw [hs e he]; exact (List.length_pos_iff.2 hpre).ne), ih _ (by simp)]

theorem disc_forced0 (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 = 0) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) : (forced G s).disclose t h = G.disclose t h :=
  forced_disc_of _ _ _ _ (fun D hD => by
    have := hs _ hD; simp only at this; exact (List.length_pos_iff.2 hne).ne' this)

theorem next_forced0 (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 = 0) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) : (forced G s).next t h = G.next t h :=
  forced_next_of _ _ _ _ (fun e he => by rw [hs e he]; exact (List.length_pos_iff.2 hne).ne)

theorem init_forced0 (G : SenderStrategy Θ) (x' : Experiment Θ × ℕ) :
    (forced G [(0, SAct.exp x'.1 x'.2)]).init = PMF.pure x'.1 :=
  forced_init_exp _ _ _ x'.2 (by simp) (by simp)

section Head

variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])

include hx in
theorem devsQ_head0B : devsQ (sigB E N σE v0 cc Jf th0) 0 [x'] ∅ = [(0, SAct.exp x'.1 x'.2)] := by
  have h1 := disc_single_one' _ (sigB_wf E N σE v0 cc Jf th0) 0 x'
  simp only [devsQ, prefDevs, expDevs, stopDevs, discDevs, init_offB E N σE v0 cc Jf th0 hx, h1]
  simp

include hx in
theorem Fd_head0B : Fd (sigB E N σE v0 cc Jf th0) 0 [x'] ∅ = 1 := by
  rw [Fd, devsQ_head0B E N σE v0 cc Jf th0 hx]
  have hd := disc_forced0 (sigB E N σE v0 cc Jf th0) [(0, SAct.exp x'.1 x'.2)] (by simp) 0 [x']
    (by simp)
  simp only [stratF, stratPath, stratStep, init_forced0, hd,
    disc_single_one' _ (sigB_wf E N σE v0 cc Jf th0) 0 x']
  simp

include hx hnr in
theorem devsQ_revB {θ : Θ} (hθ : x'.1 θ x'.2 ≠ 0) {t : ℕ} (ht : t ≠ N) (hc0 : 0 < cc x' θ)
    (hc1 : cc x' θ ≤ 1) :
    devsQ (sigB E N σE v0 cc Jf th0) t [x', (revE, code θ)] ∅ = [(0, SAct.exp x'.1 x'.2)] := by
  have hn1 : (sigB E N σE v0 cc Jf th0).next t [x'] = PMF.pure (some revE) :=
    nextB_t_nr E N σE Jf ht (offHead_cons σE hx []) hnr
  have hn2 : (sigB E N σE v0 cc Jf th0).next t [x', (revE, code θ)] = PMF.pure none :=
    nextB_t_rev E N σE Jf ht (offHead_cons σE hx _) (revealed_rev hθ)
  have hd : (sigB E N σE v0 cc Jf th0).disclose t [x', (revE, code θ)] ∅ =
      ENNReal.ofReal (cc x' θ) := by
    show discB E N σE v0 cc Jf th0 t _ ∅ = _
    rw [discB_main E N σE v0 cc Jf th0 ht hx, decode_code, mixD_empty hc0.le hc1]
  have hd' : ENNReal.ofReal (cc x' θ) ≠ 0 := by simpa using hc0
  simp only [devsQ, prefDevs, expDevs, stopDevs, discDevs, init_offB E N σE v0 cc Jf th0 hx, hn1,
    hn2, hd, hd']
  simp [PMF.pure_apply]

include hx hnr in
theorem Fd_revB {θ : Θ} (hθ : x'.1 θ x'.2 ≠ 0) {t : ℕ} (ht : t ≠ N) (hc0 : 0 < cc x' θ)
    (hc1 : cc x' θ ≤ 1) :
    Fd (sigB E N σE v0 cc Jf th0) t [x', (revE, code θ)] ∅ = ENNReal.ofReal (cc x' θ) := by
  rw [Fd, devsQ_revB E N σE v0 cc Jf th0 hx hnr hθ ht hc0 hc1]
  set G := sigB E N σE v0 cc Jf th0
  have hs0 : ∀ e ∈ [(0, SAct.exp x'.1 x'.2)], e.1 = 0 := by simp
  have hn1 : (forced G [(0, SAct.exp x'.1 x'.2)]).next t [x'] = PMF.pure (some revE) := by
    rw [next_forced0 _ _ hs0 _ _ (by simp)]
    exact nextB_t_nr E N σE Jf ht (offHead_cons σE hx []) hnr
  have hn2 : (forced G [(0, SAct.exp x'.1 x'.2)]).next t [x', (revE, code θ)] = PMF.pure none := by
    rw [next_forced0 _ _ hs0 _ _ (by simp)]
    exact nextB_t_rev E N σE Jf ht (offHead_cons σE hx _) (revealed_rev hθ)
  have hd : (forced G [(0, SAct.exp x'.1 x'.2)]).disclose t [x', (revE, code θ)] ∅ =
      ENNReal.ofReal (cc x' θ) := by
    rw [disc_forced0 _ _ hs0 _ _ (by simp)]
    show discB E N σE v0 cc Jf th0 t _ ∅ = _
    rw [discB_main E N σE v0 cc Jf th0 ht hx, decode_code, mixD_empty hc0.le hc1]
  simp only [stratF, stratPath, stratStep, init_forced0, hn1, hn2, hd, List.singleton_append,
    List.cons_append, List.nil_append]
  split_ifs <;> simp

/-- the uninformative tail of a chain is prescribed with probability one -/
theorem stratStep_unifs (hN : True) :
    ∀ (k : ℕ) (pre : Hist Θ), OffHead σE pre → chainOut (ejAt E Jf) pre ≠ none →
      stratStep (sigB E N σE v0 cc Jf th0) N pre (List.replicate k (unifE, 0)) = 1 := by
  intro k
  induction k with
  | zero => intros; simp [stratStep]
  | succ k ih =>
    intro pre hoff hc
    rw [List.replicate_succ]
    simp only [stratStep]
    have hn : (sigB E N σE v0 cc Jf th0).next N pre = PMF.pure (some unifE) :=
      nextB_chain E N σE Jf hoff hc
    rw [hn]
    have hoff' : OffHead σE (pre ++ [(unifE, 0)]) := by
      obtain ⟨y, r, hr, hy⟩ := hoff
      exact ⟨y, r ++ [(unifE, 0)], by rw [hr]; simp, hy⟩
    rw [ih _ hoff' (by rw [chainOut_snoc_unif]; exact hc)]
    simp [PMF.pure_apply]

theorem cH_last (x' : Experiment Θ × ℕ) :
    (cH E N Jf x').getLast? = some (if N - 1 = 0 then (ejAt E Jf [x'], ocode Θ (none : Option A))
      else (unifE, 0)) := by
  unfold cH
  rcases Nat.eq_zero_or_pos (N - 1) with h0 | h0
  · rw [h0, if_pos rfl]; simp
  · rw [if_neg (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, N - 1 = k + 1 := ⟨N - 2, by omega⟩
    rw [hk, List.replicate_succ', ← List.append_assoc]
    simp only [List.getLast?_append, List.getLast?_singleton]; rfl

theorem chainOut_cH (x' : Experiment Θ × ℕ) :
    chainOut (ejAt E Jf) (cH E N Jf x') = some (ocode Θ (none : Option A)) := by
  unfold cH; rw [chainOut_cH_pre]

include hx in
theorem discB_cH (hN : 1 ≤ N) : discB E N σE v0 cc Jf th0 N (cH E N Jf x') = PMF.pure ∅ := by
  have hlen := cH_length E N Jf hN x'
  have hco := chainOut_cH E N Jf x'
  have hnd : ¬ ∃ a g, DesA E N σE v0 (cH E N Jf x') a g := by
    refine not_desA_of_last E N σE v0 ?_ (cH_last E N Jf x')
    split_ifs
    · exact ejE_ne_revE E _ _
    · exact unifE_ne_revE E
  unfold discB
  rw [if_neg (not_not.2 (by unfold cH; exact offHead_cons σE hx _)), if_pos rfl, dif_neg hnd,
    if_pos ⟨hlen, by rw [hco]; simp⟩, hco]
  simp [odecode_ocode]

include hx hnr in
theorem devsQ_NB (hN : 1 ≤ N) :
    devsQ (sigB E N σE v0 cc Jf th0) N (cH E N Jf x') ∅ = [(0, SAct.exp x'.1 x'.2)] := by
  set G := sigB E N σE v0 cc Jf th0
  have hc0 : chainOut (ejAt E Jf) [x'] = none := chainOut_single E Jf x'
  have hn1 : G.next N [x'] = PMF.pure (some (ejAt E Jf [x'])) :=
    nextB_N_ej E N σE Jf (offHead_cons σE hx []) hc0 hnr
  -- no experiment deviation along the unifs
  have hexp : ∀ k (pre : Hist Θ), OffHead σE pre → chainOut (ejAt E Jf) pre ≠ none →
      expDevs G N pre (List.replicate k (unifE, 0)) = [] := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro pre hoff hc
      rw [List.replicate_succ]
      simp only [expDevs]
      have hn : G.next N pre = PMF.pure (some unifE) := nextB_chain E N σE Jf hoff hc
      rw [hn, if_neg (by simp [PMF.pure_apply])]
      have hoff' : OffHead σE (pre ++ [(unifE, 0)]) := by
        obtain ⟨y, r, hr, hy⟩ := hoff
        exact ⟨y, r ++ [(unifE, 0)], by rw [hr]; simp, hy⟩
      rw [ih _ hoff' (by rw [chainOut_snoc_unif]; exact hc)]; rfl
  have hlen := cH_length E N Jf hN x'
  have hdisc : G.disclose N (cH E N Jf x') ∅ = 1 := by
    show discB E N σE v0 cc Jf th0 N _ ∅ = 1
    rw [discB_cH E N σE v0 cc Jf th0 hx hN]; simp [PMF.pure_apply]
  have hp : prefDevs G N (cH E N Jf x') = [(0, SAct.exp x'.1 x'.2)] := by
    show prefDevs G N (x' :: ((ejAt E Jf [x'], ocode Θ (none : Option A)) ::
      List.replicate (N - 1) (unifE, 0))) = _
    rw [prefDevs, if_pos (init_offB E N σE v0 cc Jf th0 hx), expDevs, hn1, PMF.pure_apply,
      if_pos rfl, if_neg one_ne_zero, List.nil_append,
      hexp _ ([x'] ++ [(ejAt E Jf [x'], ocode Θ (none : Option A))]) (offHead_cons σE hx _) (by
        rw [chainOut_snoc_ejAt E Jf (h := [x']) (by simp)]; simp)]
    simp
  unfold devsQ
  rw [hp]
  simp only [stopDevs, discDevs, hlen, hdisc]
  simp

include hx hnr in
theorem Fd_NB (hN : 1 ≤ N) : Fd (sigB E N σE v0 cc Jf th0) N (cH E N Jf x') ∅ = 1 := by
  rw [Fd, devsQ_NB E N σE v0 cc Jf th0 hx hnr hN]
  set G := sigB E N σE v0 cc Jf th0
  have hs0 : ∀ e ∈ [(0, SAct.exp x'.1 x'.2)], e.1 = 0 := by simp
  have hlen := cH_length E N Jf hN x'
  have hdisc : G.disclose N (cH E N Jf x') ∅ = 1 := by
    show discB E N σE v0 cc Jf th0 N _ ∅ = 1
    rw [discB_cH E N σE v0 cc Jf th0 hx hN]; simp [PMF.pure_apply]
  have hc0 : chainOut (ejAt E Jf) [x'] = none := chainOut_single E Jf x'
  have hn1 : G.next N [x'] = PMF.pure (some (ejAt E Jf [x'])) :=
    nextB_N_ej E N σE Jf (offHead_cons σE hx []) hc0 hnr
  unfold stratF stratPath
  rw [init_forced0, disc_forced0 _ _ hs0 _ _ (by unfold cH; simp), hdisc]
  have hst : stratStep (forced G [(0, SAct.exp x'.1 x'.2)]) N [x']
      ((ejAt E Jf [x'], ocode Θ (none : Option A)) :: List.replicate (N - 1) (unifE, 0)) = 1 := by
    rw [stratStep_forced0 _ _ hs0 _ _ _ (by simp)]
    simp only [stratStep, hn1, PMF.pure_apply, if_true, one_mul]
    rw [stratStep_unifs E N σE v0 cc Jf th0 trivial _
      ([x'] ++ [(ejAt E Jf [x'], ocode Θ (none : Option A))]) (offHead_cons σE hx _)
      (by rw [chainOut_snoc_ejAt E Jf (h := [x']) (by simp)]; simp)]
  have hcH : cH E N Jf x' = x' :: ((ejAt E Jf [x'], ocode Θ (none : Option A)) ::
      List.replicate (N - 1) (unifE, 0)) := rfl
  rw [hcH]
  simp only [hst]
  have : ¬ ((x' :: (ejAt E Jf [x'], ocode Θ (none : Option A)) ::
      List.replicate (N - 1) (unifE, 0)).length ≤ N) := by simp; omega
  simp [this]
  intro h; omega

end Head

end Bnd

end SelectiveDisclosure


/-! Bounded support: the weight of the head class and the receiver belief at a non-revealed
off-path head set `[x']`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- the mass of the revealing types `1 ≤ t`, `t ≠ N` -/
noncomputable def prevMass (p : PMF ℕ) (N : ℕ) : ENNReal := ∑' t, if t = 0 ∨ t = N then 0 else p t

theorem lik_unifs (θ : Θ) (h : Hist Θ) (k : ℕ) :
    lik θ (h ++ List.replicate k (unifE, 0)) = lik θ h := by
  simp [lik, List.map_append, List.prod_append, unifE, PMF.pure_apply]

theorem lik_cH (θ : Θ) (x' : Experiment Θ × ℕ) :
    lik θ (cH E N Jf x') = lik θ [x'] * ejAt E Jf [x'] θ (ocode Θ (none : Option A)) := by
  unfold cH
  rw [lik_unifs]
  simp [lik]

theorem tsum_head (p : PMF ℕ) (hN : N ≠ 0) (L e oc : ENNReal) :
    ∑' t, (if t = 0 then p 0 * L else if t = N then p N * L * e else p t * L * oc) =
      L * (p 0 + prevMass p N * oc + p N * e) := by
  have hpt : ∀ t, (if t = 0 then p 0 * L else if t = N then p N * L * e else p t * L * oc) =
      L * ((if t = 0 then p 0 else 0) + (if t = N then p N * e else 0) +
        (if t = 0 ∨ t = N then 0 else p t) * oc) := by
    intro t
    by_cases h0 : t = 0
    · subst h0; simp [Ne.symm hN]; ring
    · by_cases h1 : t = N
      · subst h1; simp [h0]; ring
      · simp [h0, h1]; ring
  rw [tsum_congr hpt, ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_eq,
    tsum_ite_eq, ENNReal.tsum_mul_right, prevMass]
  ring

section Head

variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])

include hx hnr in
/-- the weight of the off-path head set `[x']` in state `θ`, in its first class -/
theorem S_headB (p : PMF ℕ) (hN : 1 ≤ N) (hmax : ∀ t, N < t → p t = 0)
    (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1) (θ : Θ) :
    (genLex E p (sigB E N σE v0 cc Jf th0) (rank revE (rkO E) N)).S
      (recvInfo p [x'] ∩ {P | P.θ = θ} ∩ (genLex E p (sigB E N σE v0 cc Jf th0)
        (rank revE (rkO E) N)).cls (key revE (rkO E) N 0 [(0, SAct.exp x'.1 x'.2)])) =
      E.prior θ * (lik θ [x'] * (p 0 + prevMass p N * ENNReal.ofReal (cc x' θ) +
        p N * ejAt E Jf [x'] θ (ocode Θ (none : Option A)))) := by
  set G := sigB E N σE v0 cc Jf th0 with hG
  set R := rank (revE : Experiment Θ) (rkO E) N
  rw [show key revE (rkO E) N 0 [(0, SAct.exp x'.1 x'.2)] = R.κ' 0 [(0, SAct.exp x'.1 x'.2)] from rfl]
  rw [genLex_S_theta E p _ R (recvInfo p [x'])
    {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x']} θ _ ?hX]
  case hX =>
    intro q hpos
    constructor
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
  congr 1
  set Z := {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x']} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = R.κ' 0 [(0, SAct.exp x'.1 x'.2)]} with hZ
  by_cases hθ : x'.1 θ x'.2 = 0
  · have hL : lik θ [x'] = 0 := by simp [lik, hθ]
    rw [hL, zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun q => ?_
    by_cases hq : q ∈ Z
    · rw [Set.indicator_of_mem hq]
      obtain ⟨y, r, hy⟩ : ∃ y r, q.2.1 = y :: r := by
        cases hh : q.2.1 with
        | nil => exact absurd hh hq.2.1.2.1
        | cons y r => exact ⟨y, r, rfl⟩
      have hd := hq.1.2
      rw [hy] at hd
      simp only [disclosed, List.cons.injEq] at hd
      rw [hy, hd.1]; simp [lik, hθ]
    · exact Set.indicator_of_notMem hq _
  have hN0 : N ≠ 0 := by omega
  let i : ℕ → ℕ × Hist Θ × Finset ℕ := fun t =>
    if t = 0 then (0, [x'], ∅) else if t = N then (N, cH E N Jf x', ∅)
    else (t, [x', (revE, code θ)], ∅)
  have hi1 : ∀ t, (i t).1 = t := by
    intro t
    by_cases h : t = 0
    · simp [i, h]
    · by_cases h' : t = N
      · simp [i, h, h', hN0]
      · simp [i, h, h']
  have hinj : Function.Injective i := fun a b h => by rw [← hi1 a, ← hi1 b, h]
  have hsupp : Function.support (fun q => Z.indicator
      (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q) ⊆ Set.range i := by
    intro q hq
    have hq' : q ∈ Z := by
      by_contra hn; exact hq (Set.indicator_of_notMem hn _)
    have hlik : lik θ q.2.1 ≠ 0 := by
      intro h0; apply hq; simp only [Set.indicator_of_mem hq', h0, mul_zero, zero_mul]
    have hpos : ∀ y ∈ q.2.1, y.1 θ y.2 ≠ 0 := by
      by_contra hn; exact hlik (lik_eq_zero hn)
    have hdev := R.inj _ _ _ _ hq'.2.2
    have htN : q.1 ≤ N := by
      by_contra hc; exact hq'.2.1.1 (hmax _ (by omega))
    rcases classify_headB hN hx hnr hq'.2.1 htN hq'.1.2 hdev hpos with ⟨h1, h2, h3⟩ |
      ⟨h1, h1', h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨0, by simp only [i, if_true]; ext <;> simp [h1, h2, h3]⟩
    · exact ⟨q.1, by simp only [i, if_neg (show q.1 ≠ 0 by omega), if_neg h1']; ext <;> simp [h2, h3]⟩
    · exact ⟨N, by simp only [i, if_neg hN0, if_true]; ext <;> simp [h1, h2, h3]⟩
  rw [← Function.Injective.tsum_eq hinj hsupp]
  have hval : ∀ t, Z.indicator (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) (i t) =
      if t = 0 then p 0 * lik θ [x'] else if t = N then
        p N * lik θ [x'] * ejAt E Jf [x'] θ (ocode Θ (none : Option A))
      else p t * lik θ [x'] * ENNReal.ofReal (cc x' θ) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [i, if_true]
      by_cases hp : p 0 = 0
      · rw [hp, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      · have hF : Feas0 p 0 [x'] ∅ := ⟨hp, by simp, by simp, by simp⟩
        rw [Set.indicator_of_mem (show ((0 : ℕ), [x'], (∅ : Finset ℕ)) ∈ Z from
          ⟨⟨hF, by simp [disclosed]⟩, hF, by
          show R.κ' 0 (devsQ G 0 [x'] ∅) = _
          rw [devsQ_head0B E N σE v0 cc Jf th0 hx]⟩)]
        rw [show Fd G 0 [x'] ∅ = 1 from Fd_head0B E N σE v0 cc Jf th0 hx, mul_one]
    · by_cases htN : t = N
      · subst htN
        simp only [i, if_neg ht, if_true]
        by_cases hp : p t = 0
        · rw [hp, zero_mul, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
        have hF : Feas0 p t (cH E t Jf x') ∅ :=
          ⟨hp, by simp [cH], by rw [cH_length E t Jf hN x'], by simp⟩
        rw [Set.indicator_of_mem (show (t, cH E t Jf x', (∅ : Finset ℕ)) ∈ Z from
          ⟨⟨hF, by simp [disclosed, cH]⟩, hF, by
          show R.κ' t (devsQ G t (cH E t Jf x') ∅) = _
          rw [devsQ_NB E t σE v0 cc Jf th0 hx hnr hN]
          exact R.share t 0 _ (by simp)⟩)]
        rw [show Fd G t (cH E t Jf x') ∅ = 1 from Fd_NB E t σE v0 cc Jf th0 hx hnr hN, mul_one,
          lik_cH, mul_assoc]
      simp only [i, if_neg ht, if_neg htN]
      by_cases hp : p t = 0
      · rw [hp, zero_mul, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      have htle : t ≤ N := by by_contra hc; exact hp (hmax _ (by omega))
      have hF : Feas0 p t [x', (revE, code θ)] ∅ :=
        ⟨hp, by simp, by simp; omega, by simp⟩
      have hLik : lik θ [x', (revE, code θ)] = lik θ [x'] := by
        simp [lik, revE, PMF.pure_apply]
      rcases (hc θ).1.lt_or_eq with hc0 | hc0
      · rw [Set.indicator_of_mem (show (t, [x', (revE, code θ)], (∅ : Finset ℕ)) ∈ Z from
          ⟨⟨hF, by simp [disclosed]⟩, hF, by
          show R.κ' t (devsQ G t [x', (revE, code θ)] ∅) = _
          rw [devsQ_revB E N σE v0 cc Jf th0 hx hnr hθ htN hc0 (hc θ).2]
          exact R.share t 0 _ (by simp)⟩)]
        rw [show Fd G t [x', (revE, code θ)] ∅ = ENNReal.ofReal (cc x' θ) from
          Fd_revB E N σE v0 cc Jf th0 hx hnr hθ htN hc0 (hc θ).2, hLik]
      · rw [← hc0, ENNReal.ofReal_zero, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨-, -, hk⟩
        have hdev := R.inj _ _ _ _ hk
        have hd0 : G.disclose t [x', (revE, code θ)] ∅ = 0 := by
          show discB E N σE v0 cc Jf th0 t _ ∅ = _
          rw [discB_main E N σE v0 cc Jf th0 htN hx, decode_code, ← hc0,
            mixD_empty le_rfl zero_le_one, ENNReal.ofReal_zero]
        have : discDevs G t [x', (revE, code θ)] ∅ ≠ [] := by
          unfold discDevs; rw [if_pos hd0]; simp
        apply this
        have hl := congrArg List.length hdev
        simp only [devsQ, List.length_append, List.length_singleton] at hl
        exact List.length_eq_zero_iff.1 (by
          have : (prefDevs G t [x', (revE, code θ)]).length ≥ 1 := by
            have hi0 : G.init x'.1 = 0 := init_offB E N σE v0 cc Jf th0 hx
            simp only [prefDevs, hi0]; simp
          omega)
  rw [tsum_congr hval, tsum_head N p hN0]

end Head

end Bnd

end SelectiveDisclosure


/-! Bounded support: the receiver belief at a non-revealed off-path head set `[x']`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem devs_headB {p : PMF ℕ} {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {P : Play Θ}
    (hP : P ∈ recvInfo p [x']) :
    ∃ l, devs (sigB E N σE v0 cc Jf th0) P = [(0, SAct.exp x'.1 x'.2)] ++ l := by
  obtain ⟨y, r, hy⟩ : ∃ y r, P.hs = y :: r := by
    cases hh : P.hs with
    | nil => exact absurd hh hP.1.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hd := hP.2
  rw [hy] at hd
  simp only [disclosed, List.cons.injEq] at hd
  rw [hd.1] at hy
  have hi0 : (sigB E N σE v0 cc Jf th0).init x'.1 = 0 := init_offB E N σE v0 cc Jf th0 hx
  refine ⟨expDevs (sigB E N σE v0 cc Jf th0) P.t [x'] r ++
    stopDevs (sigB E N σE v0 cc Jf th0) P.t P.hs ++
    discDevs (sigB E N σE v0 cc Jf th0) P.t P.hs P.D, ?_⟩
  rw [devs, hy, prefDevs, hi0, if_pos rfl]
  simp only [List.append_assoc]

theorem LexData_exists_of_S_ne {K : Type*} [LinearOrder K] [WellFoundedLT K] {p : PMF ℕ}
    (L : Infra.LexData Θ K p) {X : Set (Play Θ)} (h : L.S X ≠ 0) : ∃ P ∈ X, L.w P ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  unfold Infra.LexData.S
  refine ENNReal.tsum_eq_zero.2 fun P => ?_
  by_cases hP : P ∈ X
  · rw [Set.indicator_of_mem hP]; exact hn P hP
  · exact Set.indicator_of_notMem hP _

/-- the head weight `W θ = lik θ [x'] (p₀ + p_rev c(θ) + p_N J(θ, none)/π̂(θ))` -/
noncomputable def WH (p : PMF ℕ) (x' : Experiment Θ × ℕ) (θ : Θ) : ENNReal :=
  lik θ [x'] * (p 0 + prevMass p N * ENNReal.ofReal (cc x' θ) +
    p N * ejAt E Jf [x'] θ (ocode Θ (none : Option A)))

section Head

variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])

include hx hnr in
/-- **Belief at an off-path head set (bounded support).** If the head class has positive weight,
the receiver's belief at `[x']` is proportional to `prior θ * WH θ`. -/
theorem recvBelief_headB (p : PMF ℕ) (hN : 1 ≤ N) (hmax : ∀ t, N < t → p t = 0)
    (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
    (hW : ∑ θ, E.prior θ * WH E N cc Jf p x' θ ≠ 0) (θ : Θ) :
    recvBelief (genLex E p (sigB E N σE v0 cc Jf th0) (rank revE (rkO E) N)).nu p [x'] θ =
      ((E.prior θ * WH E N cc Jf p x' θ) / ∑ θ', E.prior θ' * WH E N cc Jf p x' θ').toReal := by
  set G := sigB E N σE v0 cc Jf th0 with hG
  set R := rank (revE : Experiment Θ) (rkO E) N
  set L := genLex E p G R
  have hS := S_headB E N σE v0 cc Jf th0 hx hnr p hN hmax hc
  refine L.recvBelief_eq E.prior [x'] (key revE (rkO E) N 0 [(0, SAct.exp x'.1 x'.2)]) ?hk ?hmin
    (WH E N cc Jf p x') (fun θ => hS θ) θ
  case hk =>
    obtain ⟨θ1, -, hθ1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
    have hθ1' : L.S (recvInfo p [x'] ∩ {P | P.θ = θ1} ∩
        L.cls (key revE (rkO E) N 0 [(0, SAct.exp x'.1 x'.2)])) ≠ 0 := by
      rw [hS θ1]; exact hθ1
    obtain ⟨P, hP, -⟩ := LexData_exists_of_S_ne L hθ1'
    exact ⟨P, hP.1.1, hP.2.2⟩
  case hmin =>
    intro P hP
    obtain ⟨l, hl⟩ := devs_headB E N σE v0 cc Jf th0 hx hP
    show R.κ' 0 _ ≤ R.κ' P.t (devs G P)
    rw [hl, R.share 0 P.t _ (by simp)]
    rcases eq_or_ne l [] with h0 | h0
    · rw [h0, List.append_nil]
    · exact (R.mono _ _ _ h0).le

end Head

end Bnd

end SelectiveDisclosure


/-! Bounded support: the head belief in real form,
`β(θ) ∝ π̂(θ) (p₀ + p_rev c(θ)) + p_N J(θ, none)`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- the unnormalized head belief -/
noncomputable def numB (p0 pm pN : ℝ) (b c : Θ → ℝ) (J : Θ → Option A → ℝ) (θ : Θ) : ℝ :=
  b θ * (p0 + pm * c θ) + pN * J θ none

theorem ejE_apply_ocode {J : Θ → Option A → ℝ} {b : Θ → ℝ} {θ : Θ} (hb : 0 < b θ)
    (hJ0 : ∀ o, 0 ≤ J θ o) (hJ1 : ∑ o, J θ o = b θ) (o : Option A) :
    ejE J b θ (ocode Θ o) = ENNReal.ofReal (J θ o / b θ) := by
  have hw : (∀ o, 0 ≤ J θ o / b θ) ∧ ∑ o, J θ o / b θ = 1 :=
    ⟨fun o => div_nonneg (hJ0 o) hb.le, by rw [← Finset.sum_div, hJ1, div_self hb.ne']⟩
  unfold ejE
  rw [PMF.map_apply]
  rw [tsum_eq_single o]
  · rw [if_pos rfl, vecPMF_apply hw]
  · intro o' ho'
    rw [if_neg (fun h => ho' (ocode_inj h).symm)]

theorem prevMass_le_one (p : PMF ℕ) : prevMass p N ≤ 1 := by
  rw [prevMass, ← PMF.tsum_coe p]
  exact ENNReal.tsum_le_tsum fun t => by split_ifs <;> simp

theorem WH_toReal {p : PMF ℕ} {x' : Experiment Θ × ℕ}
    (hJ : Jf [x'] ∈ LP.jointSet E (naiveBelief E [x'])) (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
    (hZ : 0 < ∑ θ, naiveLik E [x'] θ) (θ : Θ) :
    (E.prior θ * WH E N cc Jf p x' θ).toReal = (∑ θ, naiveLik E [x'] θ) *
      numB (p 0).toReal (prevMass p N).toReal (p N).toReal (naiveBelief E [x']) (cc x')
        (Jf [x']) θ := by
  set Z := ∑ θ, naiveLik E [x'] θ
  have hnl : (E.prior θ).toReal * (lik θ [x']).toReal = naiveLik E [x'] θ := by
    rw [lik_toReal]; rfl
  have hpm : prevMass p N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prevMass_le_one N p)
  have hej : ejAt E Jf [x'] θ (ocode Θ (none : Option A)) ≠ ⊤ := PMF.apply_ne_top _ _
  unfold WH
  rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul, hnl,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top hpm ENNReal.ofReal_ne_top⟩) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) hej),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top hpm ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc θ).1]
  have hnn : 0 ≤ naiveLik E [x'] θ := by
    unfold naiveLik
    exact mul_nonneg ((Infra.prior_simplex E).1 θ) (List.prod_nonneg fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg)
  rcases hnn.lt_or_eq with hpos | hzero
  · have hb : 0 < naiveBelief E [x'] θ := div_pos hpos hZ
    rw [show ejAt E Jf [x'] θ (ocode Θ (none : Option A)) = _ from
      ejE_apply_ocode hb (hJ.1 θ) (hJ.2.1 θ) none,
      ENNReal.toReal_ofReal (div_nonneg (hJ.1 θ none) hb.le)]
    unfold numB
    have hnb : naiveBelief E [x'] θ = naiveLik E [x'] θ / Z := rfl
    rw [hnb] at hb ⊢
    field_simp
  · have hb : naiveBelief E [x'] θ = 0 := by
      show naiveLik E [x'] θ / Z = 0; rw [← hzero, zero_div]
    have hJn : Jf [x'] θ none = 0 :=
      le_antisymm (hb ▸ LP.jointSet_bound E hJ θ none) (hJ.1 θ none)
    unfold numB
    rw [← hzero, hb, hJn]; ring

section Head

variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])

include hx hnr in
/-- **Belief at an off-path head set, real form.** -/
theorem recvBelief_headB_real (p : PMF ℕ) (hN : 1 ≤ N) (hmax : ∀ t, N < t → p t = 0)
    (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
    (hJ : Jf [x'] ∈ LP.jointSet E (naiveBelief E [x'])) (hZ : 0 < ∑ θ, naiveLik E [x'] θ)
    (hpos : 0 < ∑ θ, numB (p 0).toReal (prevMass p N).toReal (p N).toReal (naiveBelief E [x'])
      (cc x') (Jf [x']) θ) (θ : Θ) :
    recvBelief (genLex E p (sigB E N σE v0 cc Jf th0) (rank revE (rkO E) N)).nu p [x'] θ =
      numB (p 0).toReal (prevMass p N).toReal (p N).toReal (naiveBelief E [x']) (cc x')
        (Jf [x']) θ / ∑ θ', numB (p 0).toReal (prevMass p N).toReal (p N).toReal
          (naiveBelief E [x']) (cc x') (Jf [x']) θ' := by
  have hfin : ∀ θ, E.prior θ * WH E N cc Jf p x' θ ≠ ⊤ := by
    intro θ
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (lik_ne_top θ _) ?_)
    have hpm : prevMass p N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prevMass_le_one N p)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top hpm ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)⟩
  have hsum : (∑ θ, E.prior θ * WH E N cc Jf p x' θ).toReal = (∑ θ, naiveLik E [x'] θ) *
      ∑ θ, numB (p 0).toReal (prevMass p N).toReal (p N).toReal (naiveBelief E [x']) (cc x')
        (Jf [x']) θ := by
    rw [ENNReal.toReal_sum (fun θ _ => hfin θ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => WH_toReal E N cc Jf hJ hc hZ θ
  have hW : ∑ θ, E.prior θ * WH E N cc Jf p x' θ ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hsum
    exact (mul_pos hZ hpos).ne' hsum.symm
  rw [recvBelief_headB E N σE v0 cc Jf th0 hx hnr p hN hmax hc hW θ, ENNReal.toReal_div, hsum,
    WH_toReal E N cc Jf hJ hc hZ θ, mul_div_mul_left _ _ hZ.ne']

end Head

end Bnd

end SelectiveDisclosure


/-! Bounded support, a single type `N` (`p = δ_N`): the designated head history
`[x', (revE, code θ)]` and its deviation signature. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- the designated head signature -/
noncomputable def sStar (x' : Experiment Θ × ℕ) (θ : Θ) : Sig Θ :=
  [(0, SAct.exp x'.1 x'.2), (1, SAct.exp revE (code θ))]

theorem revRule_head_empty (x' y : Experiment Θ × ℕ) (θ : Θ) :
    revRule E v0 th0 [x', y] θ ∅ =
      if v0 x' < E.uState θ ∨ (v0 x' = E.uState θ ∧ θ ≠ th0 x') then 0 else 1 := by
  have hc : (vOf v0 [x', y] < E.uState θ ∨
      (vOf v0 [x', y] = E.uState θ ∧ ∃ x'' r, [x', y] = x'' :: r ∧ θ ≠ th0 x'')) ↔
      (v0 x' < E.uState θ ∨ (v0 x' = E.uState θ ∧ θ ≠ th0 x')) := by
    simp only [vOf, List.cons.injEq]
    constructor
    · rintro (h | ⟨h1, x'', r, ⟨rfl, -⟩, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, x', [y], ⟨rfl, rfl⟩, h2⟩
  unfold revRule
  by_cases h : v0 x' < E.uState θ ∨ (v0 x' = E.uState θ ∧ θ ≠ th0 x')
  · rw [if_pos (hc.2 h), if_pos h, PMF.pure_apply, if_neg]
    intro he
    have : (1 : ℕ) ∈ Finset.Icc 1 ([x', y].length - 1) := by simp
    rw [← he] at this; simp at this
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h, PMF.pure_apply, if_pos rfl]

variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE)

include hx in
theorem discB_revhead {θ : Θ} (hθ : x'.1 θ x'.2 ≠ 0) :
    discB E N σE v0 cc Jf th0 N [x', (revE, code θ)] = revRule E v0 th0 [x', (revE, code θ)] θ := by
  have hoff : OffHead σE [x', (revE, code θ)] := offHead_cons σE hx _
  have hc : chainOut (ejAt E Jf) [x', (revE, code θ)] = none :=
    chainOut_snoc_revE E Jf [x'] (code θ)
  have hnd : ¬ ∃ a g, DesA E N σE v0 [x', (revE, code θ)] a g := by
    rintro ⟨a, g, hA⟩
    have h1 := hA.1
    simp only [List.cons.injEq] at h1
    obtain ⟨-, h2⟩ := h1
    have : g = [] := by simpa using congrArg List.length h2
    exact hA.2.1 this
  have hr : Revealed [x', (revE, code θ)] := revealed_rev hθ
  have hθS : θ ∈ St [x', (revE, code θ)] := mem_St.2 (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hθ
    · simp [revE, PMF.pure_apply])
  have hch : Classical.choose hr = θ := by
    have h1 : St [x', (revE, code θ)] = {Classical.choose hr} := Classical.choose_spec hr
    rw [h1, Finset.mem_singleton] at hθS
    exact hθS.symm
  unfold discB
  rw [if_neg (not_not.2 hoff), if_pos rfl, dif_neg hnd, if_neg (fun h => h.2 hc), dif_pos hr, hch]

include hx in
theorem devsQ_desB (hnr : ¬ Revealed [x']) {θ : Θ} (hθ : x'.1 θ x'.2 ≠ 0)
    (hrr : revRule E v0 th0 [x', (revE, code θ)] θ ∅ ≠ 0) :
    devsQ (sigB E N σE v0 cc Jf th0) N [x', (revE, code θ)] ∅ = sStar x' θ := by
  have hoff : OffHead σE [x', (revE, code θ)] := offHead_cons σE hx _
  have hc : chainOut (ejAt E Jf) [x', (revE, code θ)] = none :=
    chainOut_snoc_revE E Jf [x'] (code θ)
  have hn1 : (sigB E N σE v0 cc Jf th0).next N [x'] (some revE) = 0 :=
    nextB_N_revE E N σE Jf (offHead_cons σE hx []) hnr
  have hn2 : (sigB E N σE v0 cc Jf th0).next N [x', (revE, code θ)] = PMF.pure none :=
    nextB_N_rev E N σE Jf hoff hc (revealed_rev hθ)
  have hd : (sigB E N σE v0 cc Jf th0).disclose N [x', (revE, code θ)] ∅ ≠ 0 := by
    show discB E N σE v0 cc Jf th0 N _ ∅ ≠ 0
    rw [discB_revhead E N σE v0 cc Jf th0 hx hθ]; exact hrr
  simp only [devsQ, prefDevs, expDevs, stopDevs, discDevs, init_offB E N σE v0 cc Jf th0 hx, hn1,
    hn2, hd]
  simp [PMF.pure_apply, sStar]

end Bnd

end SelectiveDisclosure


/-! Bounded support, a single type `N` (`p = δ_N`), no concealment at the head: the receiver's
belief at an off-path head set is the point mass at the designated state. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]

theorem lex_le_l {α β : Type*} [PartialOrder α] [Preorder β] {a a' : α} (b b' : β) (h : a < a') :
    toLex (a, b) ≤ toLex (a', b') := Prod.Lex.toLex_le_toLex.2 (Or.inl h)

theorem lex_le_r {α β : Type*} [PartialOrder α] [Preorder β] (a : α) {b b' : β} (h : b ≤ b') :
    toLex (a, b) ≤ toLex (a, b') := Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem desHead_sStar (x' : Experiment Θ × ℕ) (θ : Θ) : desHead revE (sStar x' θ) :=
  ⟨x'.1, x'.2, code θ, rfl⟩

theorem exh_sStar_le (N : ℕ) (x' : Experiment Θ × ℕ) (θ : Θ) (s : Sig Θ)
    (h1 : N = 1 → exh N s = 1) : exh N (sStar x' θ) ≤ exh N s := by
  by_cases hN : N = 1
  · rw [h1 hN]; exact exh_le_one _ _
  · have : exh N (sStar x' θ) = 0 := by
      unfold exh; rw [if_neg]
      rintro ⟨h0, σ, o, hm⟩
      simp only [sStar, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    rw [this]; exact Nat.zero_le _

theorem fl_sStar (N : ℕ) (x' : Experiment Θ × ℕ) (θ : Θ) : fl revE N (sStar x' θ) = 0 := by
  by_cases hN : N = 1
  · subst hN
    unfold fl; rw [if_neg]
    rintro ⟨-, h⟩
    apply h
    simp [firstExp, sStar]
  · apply fl_zero_of_exh
    unfold exh; rw [if_neg]
    rintro ⟨h0, σ, o, hm⟩
    simp only [sStar, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem c3_self (N : ℕ) (s : Sig Θ) : c3 N N s = 0 := by
  unfold c3; split_ifs <;> simp

/-- **The designated head signature is minimal.** -/
theorem key_sStar_le (rk : ℕ → ℕ) (N : ℕ) (x' : Experiment Θ × ℕ) (θ : Θ) (s : Sig Θ)
    (hlen : 2 ≤ s.length)
    (hN1 : nDisc s = 0 → nStop s = 0 → N = 1 → exh N s = 1)
    (hdes : nDisc s = 0 → nStop s = 0 → s.length = 2 → desHead revE s → s = sStar x' θ) :
    key revE rk N N (sStar x' θ) ≤ key revE rk N N s := by
  have e1 : nDisc (sStar x' θ) = 0 := by simp [nDisc, sStar, isDisc]
  have e2 : dd revE (sStar x' θ) = 1 := dd_of_nDisc revE e1
  have e3 : cth revE rk (sStar x' θ) = 0 := cth_of_dd revE rk e2
  have e4 : nStop (sStar x' θ) = 0 := by simp [nStop, sStar, isStop]
  have e8 : (sStar x' θ).length = 2 := rfl
  have e9 : wcode revE (sStar x' θ) = Ordinal.typein (@WellOrderingRel (Sig Θ)) (sStar x' θ) := by
    unfold wcode; rw [if_pos (desHead_sStar x' θ)]
  unfold key
  rw [e1, e2, e3, e4, fl_sStar, c3_self, c3_self, e8, e9]
  rcases Nat.eq_zero_or_pos (nDisc s) with hd | hd
  swap
  · exact lex_le_l _ _ hd
  rw [hd, dd_of_nDisc revE hd, cth_of_dd revE rk (dd_of_nDisc revE hd)]
  refine lex_le_r _ (lex_le_r _ (lex_le_r _ ?_))
  rcases Nat.eq_zero_or_pos (nStop s) with hst | hst
  swap
  · exact lex_le_l _ _ hst
  rw [hst]
  refine lex_le_r _ ?_
  have hex := exh_sStar_le N x' θ s (hN1 hd hst)
  rcases hex.lt_or_eq with hlt | heq
  · exact lex_le_l _ _ hlt
  rw [heq]
  refine lex_le_r _ ?_
  rcases Nat.eq_zero_or_pos (fl revE N s) with hf | hf
  swap
  · exact lex_le_l _ _ hf
  rw [hf]
  refine lex_le_r _ (lex_le_r _ ?_)
  rcases hlen.lt_or_eq with hl | hl
  · exact lex_le_l _ _ hl
  rw [← hl]
  refine lex_le_r _ ?_
  by_cases hD : desHead revE s
  · rw [hdes hd hst hl.symm hD, e9]
  · unfold wcode; rw [if_neg hD]
    exact ((Ordinal.typein_lt_type _ _).trans_le le_self_add).le

end Bnd

end SelectiveDisclosure


/-! Bounded support, `p = δ_N`, no concealment at the head: the belief at an off-path head set. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

section Head

variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])
  {p : PMF ℕ} (hN : 1 ≤ N) (hpt : ∀ t, t ≠ N → p t = 0)
  (hmin : ∀ θ, x'.1 θ x'.2 ≠ 0 → v0 x' ≤ E.uState θ)

/-- the shape of a play reaching the head set with only experiment deviations -/
theorem devs_prefB {P : Play Θ} (hP : P ∈ recvInfo p [x'])
    (hd0 : nDisc (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D) = 0)
    (hs0 : nStop (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D) = 0) :
    ∃ r, P.hs = x' :: r ∧
      devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D =
        prefDevs (sigB E N σE v0 cc Jf th0) P.t P.hs := by
  obtain ⟨hF, hd⟩ := hP
  obtain ⟨y, r, hy⟩ : ∃ y r, P.hs = y :: r := by
    cases hh : P.hs with
    | nil => exact absurd hh hF.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hyx : y = x' := by rw [hy] at hd; simp only [disclosed, List.cons.injEq] at hd; exact hd.1
  refine ⟨r, hyx ▸ hy, ?_⟩
  have hdisc := disclose_ne_of_nDisc hd0
  have hstop : stopDevs (sigB E N σE v0 cc Jf th0) P.t P.hs = [] := by
    rw [nStop_devsQ] at hs0
    unfold stopDevs at hs0 ⊢
    split_ifs at hs0 ⊢ with hc
    · simp [nStop, isStop] at hs0
    · rfl
  unfold devsQ discDevs
  rw [hstop, if_neg hdisc]; simp

include hx hnr hN hpt hmin in
/-- a designated-shape signature reaching the head set is the designated one -/
theorem des_eq_sStar {P : Play Θ} (hP : P ∈ recvInfo p [x'])
    (hd0 : nDisc (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D) = 0)
    (hs0 : nStop (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D) = 0)
    (hD : desHead revE (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D)) :
    devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D = sStar x' (th0 x') := by
  have hF := hP.1
  have htN : P.t = N := by by_contra hc; exact hF.1 (hpt _ hc)
  obtain ⟨r, hr, hpre⟩ := devs_prefB E N σE v0 cc Jf th0 hP hd0 hs0
  obtain ⟨σ0, o0, o, hso⟩ := hD
  have hi0 : (sigB E N σE v0 cc Jf th0).init x'.1 = 0 := init_offB E N σE v0 cc Jf th0 hx
  have hexp : expDevs (sigB E N σE v0 cc Jf th0) P.t [x'] r = [(1, SAct.exp revE o)] := by
    rw [hpre, hr] at hso
    simp only [prefDevs] at hso
    rw [if_pos hi0] at hso
    simp only [List.singleton_append, List.cons.injEq] at hso
    exact hso.2
  -- the first additional pair is the revealing deviation and nothing follows
  obtain ⟨y1, rest, rfl⟩ : ∃ y1 rest, r = y1 :: rest := by
    cases r with
    | nil => simp [expDevs] at hexp
    | cons y1 rest => exact ⟨y1, rest, rfl⟩
  simp only [expDevs] at hexp
  have hy1 : y1 = (revE, o) ∧ expDevs (sigB E N σE v0 cc Jf th0) P.t ([x'] ++ [y1]) rest = [] := by
    split_ifs at hexp with hdev
    · simp only [List.singleton_append, List.cons.injEq, Prod.mk.injEq, SAct.exp.injEq] at hexp
      obtain ⟨⟨-, h1, h2⟩, h3⟩ := hexp
      exact ⟨Prod.ext h1 h2, h3⟩
    · exfalso
      rw [List.nil_append] at hexp
      have := (expDevs_pos (sigB E N σE v0 cc Jf th0) P.t rest ([x'] ++ [y1]) (1, SAct.exp revE o) (by rw [hexp]; simp)).1
      simp at this
  obtain ⟨rfl, hrest⟩ := hy1
  have hθS : P.θ ∈ St P.hs := mem_St.2 hF.2.2.2.1
  have hoθ : o = code P.θ := revE_ne (hF.2.2.2.1 (revE, o) (by rw [hr]; simp))
  subst hoθ
  have hrev : Revealed ([x'] ++ [(revE, code P.θ)]) := revealed_rev (hF.2.2.2.1 x' (by rw [hr]; simp))
  have hrest0 : rest = [] := by
    cases rest with
    | nil => rfl
    | cons y2 rest' =>
      exfalso
      simp only [expDevs] at hrest
      have hn : (sigB E N σE v0 cc Jf th0).next P.t ([x'] ++ [(revE, code P.θ)]) (some y2.1) = 0 := by
        rw [htN]
        show nextB E N σE Jf N ([x'] ++ [(revE, code P.θ)]) (some y2.1) = 0
        rw [nextB_N_rev E N σE Jf (h := [x'] ++ [(revE, code P.θ)]) (offHead_cons σE hx _)
          (chainOut_snoc_revE E Jf [x'] _) hrev]
        simp [PMF.pure_apply]
      rw [if_pos hn] at hrest
      simp at hrest
  subst hrest0
  -- the disclosure is the empty set, prescribed only in the designated state
  have hDe : P.D = ∅ := by
    have hd := hP.2
    rw [hr] at hd
    exact D_empty_of_disclosed hd (by have := hF.2.2.2.2; rw [hr] at this; simpa using this)
  have hdisc := disclose_ne_of_nDisc hd0
  rw [hr, hDe, htN] at hdisc
  change discB E N σE v0 cc Jf th0 N _ ∅ ≠ 0 at hdisc
  rw [discB_revhead E N σE v0 cc Jf th0 hx (hF.2.2.2.1 x' (by rw [hr]; simp)),
    revRule_head_empty] at hdisc
  have hθ0 : P.θ = th0 x' := by
    by_contra hne
    apply hdisc
    rw [if_pos]
    have := hmin P.θ (hF.2.2.2.1 x' (by rw [hr]; simp))
    rcases this.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hne⟩
  have hn1 : (sigB E N σE v0 cc Jf th0).next N [x'] (some revE) = 0 :=
    nextB_N_revE E N σE Jf (offHead_cons σE hx []) hnr
  rw [hpre, hr, htN]
  simp only [prefDevs, expDevs]
  rw [if_pos hi0, if_pos hn1, ← hθ0]
  simp [sStar]

end Head

end Bnd

end SelectiveDisclosure


/-! Bounded support, `p = δ_N`, no concealment at the head: the receiver's belief at an off-path
head set is the point mass at the designated state `th0 x'`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

section Head

variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])
  {p : PMF ℕ} (hN : 1 ≤ N) (hpt : ∀ t, t ≠ N → p t = 0)
  (hmin : ∀ θ, x'.1 θ x'.2 ≠ 0 → v0 x' ≤ E.uState θ)
  (hJ0 : ∀ θ, x'.1 θ x'.2 ≠ 0 → ejAt E Jf [x'] θ (ocode Θ (none : Option A)) = 0)

include hx hnr hN hpt hJ0 in
/-- the head class is empty: every play reaching the head deviates again -/
theorem devs_long {P : Play Θ} (hP : P ∈ recvInfo p [x']) :
    2 ≤ (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D).length := by
  have hF := hP.1
  have htN : P.t = N := by by_contra hc; exact hF.1 (hpt _ hc)
  obtain ⟨l, hl⟩ := devs_headB E N σE v0 cc Jf th0 hx hP
  rw [devs_eq] at hl
  rw [hl]
  rcases eq_or_ne l [] with h0 | h0
  · exfalso
    rw [h0, List.append_nil] at hl
    rcases classify_headB hN hx hnr (θ := P.θ) ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩ htN.le hP.2 hl
      hF.2.2.2.1 with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, hcH, -⟩
    · omega
    · exact ht htN
    · have hmem : (ejAt E Jf [x'], ocode Θ (none : Option A)) ∈ P.hs := by rw [hcH]; simp [cH]
      have hx0 : x'.1 P.θ x'.2 ≠ 0 := hF.2.2.2.1 x' (by rw [hcH]; simp [cH])
      exact hF.2.2.2.1 _ hmem (hJ0 P.θ hx0)
  · simp only [List.length_append, List.length_singleton]
    have := List.length_pos_iff.2 h0
    omega

include hx hnr hN hpt hJ0 in
theorem exh_one_of {P : Play Θ} (hP : P ∈ recvInfo p [x'])
    (hd0 : nDisc (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D) = 0)
    (hs0 : nStop (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D) = 0) (h1 : N = 1) :
    exh N (devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D) = 1 := by
  have hF := hP.1
  have htN : P.t = N := by by_contra hc; exact hF.1 (hpt _ hc)
  have hlen := devs_long E N σE v0 cc Jf th0 hx hnr hN hpt hJ0 hP
  obtain ⟨r, hr, hpre⟩ := devs_prefB E N σE v0 cc Jf th0 hP hd0 hs0
  have hi0 : (sigB E N σE v0 cc Jf th0).init x'.1 = 0 := init_offB E N σE v0 cc Jf th0 hx
  have hs : devsQ (sigB E N σE v0 cc Jf th0) P.t P.hs P.D =
      [(0, SAct.exp x'.1 x'.2)] ++ expDevs (sigB E N σE v0 cc Jf th0) P.t [x'] r := by
    rw [hpre, hr]; simp only [prefDevs]; rw [if_pos hi0]
  rw [hs] at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (show 0 < (expDevs (sigB E N σE v0 cc Jf th0)
    P.t [x'] r).length by omega)
  have hb := expDevs_pos (sigB E N σE v0 cc Jf th0) P.t r [x'] e he
  have hrl : r.length ≤ N := by
    have := hF.2.2.1; rw [hr, htN] at this; simp at this; omega
  have he1 : e.1 = 1 := by simp at hb; omega
  have hmem : e ∈ prefDevs (sigB E N σE v0 cc Jf th0) P.t P.hs := by
    rw [← hpre, hs]; simp [he]
  obtain ⟨σ, o, he2, -⟩ := prefDevs_exp' _ _ _ e hmem
  unfold exh
  rw [if_pos]
  refine ⟨hN, σ, o, ?_⟩
  have : (N, SAct.exp σ o) = e := Prod.ext (by rw [he1, h1]) he2.symm
  rw [hs, this]; simp [he]

include hx hnr hN hpt hmin hJ0 in
/-- **The belief at an off-path head set** (single type `N`, no concealment at the head). -/
theorem recvBelief_head_desB (hpN : p N ≠ 0) (hv : v0 x' = E.uState (th0 x'))
    (hθ0 : x'.1 (th0 x') x'.2 ≠ 0) (θ : Θ) :
    recvBelief (genLex E p (sigB E N σE v0 cc Jf th0) (rank revE (rkO E) N)).nu p [x'] θ =
      if θ = th0 x' then 1 else 0 := by
  set G := sigB E N σE v0 cc Jf th0 with hG
  set R := rank (revE : Experiment Θ) (rkO E) N with hR
  set L := genLex E p G R with hL
  set k := key revE (rkO E) N N (sStar x' (th0 x')) with hk
  have hrr : revRule E v0 th0 [x', (revE, code (th0 x'))] (th0 x') ∅ ≠ 0 := by
    rw [revRule_head_empty, if_neg]
    · simp
    · rintro (h | ⟨-, h⟩)
      · rw [hv] at h; exact lt_irrefl _ h
      · exact h rfl
  refine InfraR.LexData.recvBelief_single L [x'] k ?hk ?hmin (th0 x') ?hθ θ
  case hk =>
    refine ⟨⟨th0 x', N, [x', (revE, code (th0 x'))], ∅⟩, ⟨⟨hpN, by simp, by simp; omega,
      fun y hy => ?_, by simp⟩, disclosed_empty x' _⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hθ0
      · simp [revE, PMF.pure_apply]
    · show R.κ' N (devsQ G N [x', (revE, code (th0 x'))] ∅) = k
      rw [devsQ_desB E N σE v0 cc Jf th0 hx hnr hθ0 hrr]
      rfl
  case hmin =>
    intro P hP
    have hF := hP.1
    have htN : P.t = N := by by_contra hc; exact hF.1 (hpt _ hc)
    show k ≤ R.κ' P.t (devsQ G P.t P.hs P.D)
    rw [htN]
    have hrew : devsQ G N P.hs P.D = devsQ G P.t P.hs P.D := by rw [htN]
    rw [hrew]
    exact key_sStar_le (rkO E) N x' (th0 x') _
      (devs_long E N σE v0 cc Jf th0 hx hnr hN hpt hJ0 hP)
      (fun hd0 hs0 h1 => exh_one_of E N σE v0 cc Jf th0 hx hnr hN hpt hJ0 hP hd0 hs0 h1)
      (fun hd0 hs0 _ hD => des_eq_sStar E N σE v0 cc Jf th0 hx hnr hN hpt hmin hP hd0 hs0 hD)
  case hθ =>
    intro P hP hκ
    have hF := hP.1
    have hs : devsQ G P.t P.hs P.D = sStar x' (th0 x') :=
      key_inj revE (rkO E) N P.t N _ _ hκ
    have hm : (1, SAct.exp revE (code (th0 x'))) ∈ devsQ G P.t P.hs P.D := by
      rw [hs]; simp [sStar]
    have hmem := exp_mem_devsQ hm
    exact (code_inj (revE_ne (hF.2.2.2.1 _ hmem))).symm

end Head

end Bnd

end SelectiveDisclosure


/-! A finite-dimensional fixed point for the continuation game after an initial deviation, with an
additional player choosing from a compact convex set: a mixed receiver reply at the pooling
information set, a threshold concealment rule of the revealing types, and a best reply `y ∈ K`
of a further type whose payoff `f v y` depends on the pooling value `v`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace FixedPt2

variable {Θ A Y : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- the domain `Δ(A) × [0,1]^Θ × K` -/
def dom (Θ A : Type*) [Fintype Θ] [Fintype A] (K : Set Y) : Set ((A → ℝ) × (Θ → ℝ) × Y) :=
  stdSimplex ℝ A ×ˢ (Set.Icc (0 : Θ → ℝ) 1 ×ˢ K)

theorem dom_compact {K : Set Y} (hK : IsCompact K) : IsCompact (dom Θ A K) :=
  (isCompact_stdSimplex (𝕜 := ℝ) (ι := A)).prod (isCompact_Icc.prod hK)

theorem dom_convex {K : Set Y} (hK : Convex ℝ K) : Convex ℝ (dom Θ A K) :=
  (convex_stdSimplex ℝ A).prod ((convex_Icc _ _).prod hK)

/-- the sender's payoff from a mixed receiver action -/
def val (E : Environment Θ A) (l : A → ℝ) : ℝ := ∑ a, l a * E.us a

theorem continuous_val (E : Environment Θ A) : Continuous (val E) := by
  unfold val
  exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

/-- the correspondence -/
def corr (E : Environment Θ A) (K : Set Y) (f : ℝ → Y → ℝ) (β : (Θ → ℝ) → Y → (Θ → ℝ))
    (w : Θ → ℝ) (x : (A → ℝ) × (Θ → ℝ) × Y) : Set ((A → ℝ) × (Θ → ℝ) × Y) :=
  {z | z ∈ dom Θ A K ∧ (∀ a, z.1 a ≠ 0 → a ∈ E.Astar (β x.2.1 x.2.2)) ∧
    (∀ θ, w θ < val E x.1 → z.2.1 θ = 1) ∧ (∀ θ, val E x.1 < w θ → z.2.1 θ = 0) ∧
    (∀ y' ∈ K, f (val E x.1) y' ≤ f (val E x.1) z.2.2)}

theorem astar_ne [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => E.recvPayoff π a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩

theorem corr_nonempty [Nonempty A] (E : Environment Θ A) {K : Set Y} (hKne : K.Nonempty)
    (hKc : IsCompact K) {f : ℝ → Y → ℝ} (hf : Continuous fun q : ℝ × Y => f q.1 q.2)
    (β : (Θ → ℝ) → Y → (Θ → ℝ)) (w : Θ → ℝ) (x : (A → ℝ) × (Θ → ℝ) × Y) :
    (corr E K f β w x).Nonempty := by
  classical
  obtain ⟨a0, ha0⟩ := astar_ne E (β x.2.1 x.2.2)
  have hcont : ContinuousOn (f (val E x.1)) K :=
    (hf.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
  obtain ⟨y0, hy0K, hy0⟩ := hKc.exists_isMaxOn hKne hcont
  refine ⟨(Pi.single a0 1, fun θ => if w θ < val E x.1 then 1 else 0, y0),
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hy0K⟩, ?_, ?_, ?_, fun y' hy' => hy0 hy'⟩
  · intro a; by_cases h : a = a0 <;> simp [h]
  · simp
  · intro θ; by_cases h : w θ < val E x.1 <;> simp [h]
  · intro θ; by_cases h : w θ < val E x.1 <;> simp [h]
  · intro a ha
    by_cases h : a = a0
    · rw [h]; exact ha0
    · simp [h] at ha
  · intro θ h; simp [h]
  · intro θ h; simp [not_lt.2 h.le]

theorem corr_convex (E : Environment Θ A) {K : Set Y} (hKconv : Convex ℝ K) {f : ℝ → Y → ℝ}
    (hfc : ∀ v, ConcaveOn ℝ K (f v)) (β : (Θ → ℝ) → Y → (Θ → ℝ)) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ) × Y) : Convex ℝ (corr E K f β w x) := by
  intro y hy z hz s t hs ht hst
  refine ⟨dom_convex hKconv hy.1 hz.1 hs ht hst, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha
    by_cases hya : y.1 a = 0
    · rw [hya, mul_zero, zero_add] at ha
      exact hz.2.1 a (right_ne_zero_of_mul ha)
    · exact hy.2.1 a hya
  · intro θ h
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hy.2.2.1 θ h, hz.2.2.1 θ h]; linarith
  · intro θ h
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hy.2.2.2.1 θ h, hz.2.2.2.1 θ h]; simp
  · intro y' hy'
    have h1 := hy.2.2.2.2 y' hy'
    have h2 := hz.2.2.2.2 y' hy'
    have hc := (hfc (val E x.1)).2 hy.1.2.2 hz.1.2.2 hs ht hst
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hc ⊢
    calc f (val E x.1) y' = s * f (val E x.1) y' + t * f (val E x.1) y' := by
          rw [← add_mul, hst, one_mul]
      _ ≤ s * f (val E x.1) y.2.2 + t * f (val E x.1) z.2.2 := by gcongr
      _ ≤ _ := hc

theorem continuous_recv (E : Environment Θ A) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (a : A) :
    Continuous fun q : (Θ → ℝ) × Y => E.recvPayoff (β q.1 q.2) a := by
  unfold Environment.recvPayoff
  exact continuous_finsetSum _ fun θ _ => ((continuous_apply θ).comp hβ).mul continuous_const

/-- closed graph, sequential form -/
theorem corr_limit (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ)
    {x : ℕ → (A → ℝ) × (Θ → ℝ) × Y} {x0 : (A → ℝ) × (Θ → ℝ) × Y}
    (hx : Tendsto x atTop (𝓝 x0)) {y : ℕ → (A → ℝ) × (Θ → ℝ) × Y}
    (hy : ∀ n, y n ∈ corr E K f β w (x n))
    {y0 : (A → ℝ) × (Θ → ℝ) × Y} (hy0 : Tendsto y atTop (𝓝 y0)) : y0 ∈ corr E K f β w x0 := by
  have hx1 : Tendsto (fun n => (x n).1) atTop (𝓝 x0.1) := (continuous_fst.tendsto _).comp hx
  have hx2 : Tendsto (fun n => (x n).2) atTop (𝓝 x0.2) := (continuous_snd.tendsto _).comp hx
  have hy1 : ∀ a, Tendsto (fun n => (y n).1 a) atTop (𝓝 (y0.1 a)) := fun a =>
    ((continuous_apply a).tendsto _).comp ((continuous_fst.tendsto _).comp hy0)
  have hy2 : ∀ θ, Tendsto (fun n => (y n).2.1 θ) atTop (𝓝 (y0.2.1 θ)) := fun θ =>
    ((continuous_apply θ).tendsto _).comp
      ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hy0))
  have hy3 : Tendsto (fun n => (y n).2.2) atTop (𝓝 y0.2.2) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hy0)
  have hv : Tendsto (fun n => val E (x n).1) atTop (𝓝 (val E x0.1)) :=
    ((continuous_val E).tendsto _).comp hx1
  have hx2' : Tendsto (fun n => ((x n).2.1, (x n).2.2)) atTop (𝓝 (x0.2.1, x0.2.2)) := hx2
  refine ⟨(dom_compact hKc).isClosed.mem_of_tendsto hy0 (Eventually.of_forall fun n => (hy n).1),
    ?_, ?_, ?_, ?_⟩
  · intro a ha a'
    have hev : ∀ᶠ n in atTop, (y n).1 a ≠ 0 :=
      (hy1 a).eventually (isOpen_ne.mem_nhds ha)
    have hle : ∀ᶠ n in atTop, E.recvPayoff (β (x n).2.1 (x n).2.2) a' ≤
        E.recvPayoff (β (x n).2.1 (x n).2.2) a :=
      hev.mono fun n hn => (hy n).2.1 a hn a'
    exact le_of_tendsto_of_tendsto (((continuous_recv E hβ a').tendsto _).comp hx2')
      (((continuous_recv E hβ a).tendsto _).comp hx2') hle
  · intro θ h
    have hev : ∀ᶠ n in atTop, w θ < val E (x n).1 := hv.eventually (lt_mem_nhds h)
    have : ∀ᶠ n in atTop, (y n).2.1 θ = 1 := hev.mono fun n hn => (hy n).2.2.1 θ hn
    exact tendsto_nhds_unique (hy2 θ) (tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm))
  · intro θ h
    have hev : ∀ᶠ n in atTop, val E (x n).1 < w θ := hv.eventually (gt_mem_nhds h)
    have : ∀ᶠ n in atTop, (y n).2.1 θ = 0 := hev.mono fun n hn => (hy n).2.2.2.1 θ hn
    exact tendsto_nhds_unique (hy2 θ) (tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm))
  · intro y' hy'
    have h1 : Tendsto (fun n => f (val E (x n).1) y') atTop (𝓝 (f (val E x0.1) y')) :=
      ((hf.tendsto (val E x0.1, y')).comp (hv.prodMk_nhds tendsto_const_nhds) :)
    have h2 : Tendsto (fun n => f (val E (x n).1) (y n).2.2) atTop
        (𝓝 (f (val E x0.1) y0.2.2)) :=
      ((hf.tendsto (val E x0.1, y0.2.2)).comp (hv.prodMk_nhds hy3) :)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => (hy n).2.2.2.2 y' hy')

theorem corr_closed (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ) × Y) : IsClosed (corr E K f β w x) := by
  refine isClosed_of_closure_subset fun y0 hy0 => ?_
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hy0
  exact corr_limit E hKc hf hβ w tendsto_const_nhds hy hlim

theorem corr_uhc (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ) :
    UpperHemicontinuousOn (corr E K f β w) (dom Θ A K) := by
  intro x0 _
  refine UpperHemicontinuousAt.upperHemicontinuousWithinAt _ ?_
  exact UpperHemicontinuousAt.of_sequences (dom_compact hKc).isSeqCompact
    (Eventually.of_forall fun x y hy => hy.1)
    fun x hx y hy y0 hy0 => corr_limit E hKc hf hβ w hx hy hy0

/-- **Continuation fixed point with a further best-replying player.** -/
theorem continuation_fixed_point2 [Nonempty A] (E : Environment Θ A) (K : Set Y)
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKconv : Convex ℝ K) (f : ℝ → Y → ℝ)
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) (hfc : ∀ v, ConcaveOn ℝ K (f v))
    (β : (Θ → ℝ) → Y → (Θ → ℝ)) (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2)
    (w : Θ → ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ) (y : Y), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧ y ∈ K ∧ (∀ a, l a ≠ 0 → a ∈ E.Astar (β c y)) ∧
      (∀ θ, w θ < ∑ a, l a * E.us a → c θ = 1) ∧ (∀ θ, ∑ a, l a * E.us a < w θ → c θ = 0) ∧
      (∀ y' ∈ K, f (∑ a, l a * E.us a) y' ≤ f (∑ a, l a * E.us a) y) := by
  have hne : (dom Θ A K).Nonempty := by
    obtain ⟨a0⟩ := (inferInstance : Nonempty A)
    obtain ⟨y0, hy0⟩ := hKne
    classical
    exact ⟨(Pi.single a0 1, 0, y0), ⟨fun a => by by_cases h : a = a0 <;> simp [h], by simp⟩,
      ⟨le_refl _, zero_le_one⟩, hy0⟩
  obtain ⟨x, hxK, hx⟩ := FanGlicksberg.kakutani_fan_glicksberg (dom Θ A K) hne (dom_compact hKc)
    (dom_convex hKconv) (corr E K f β w) (corr_uhc E hKc hf hβ w) (fun x _ y hy => hy.1)
    (fun x _ => corr_nonempty E hKne hKc hf β w x) (fun x _ => corr_convex E hKconv hfc β w x)
    (fun x _ => corr_closed E hKc hf hβ w x)
  exact ⟨x.1, x.2.1, x.2.2, hx.1.1.1, hx.1.1.2, fun θ => ⟨hx.1.2.1.1 θ, hx.1.2.1.2 θ⟩, hx.1.2.2,
    hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

end FixedPt2

end SelectiveDisclosure


/-! Bounded support: the head-belief map `β(c, J)` and the fixed point (`p 0 ≠ 0`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)

/-- the clamped unnormalized head belief -/
noncomputable def numBc (p0 pm pN : ℝ) (b c : Θ → ℝ) (J : Θ → Option A → ℝ) (θ : Θ) : ℝ :=
  b θ * (p0 + pm * max 0 (min 1 (c θ))) + pN * max 0 (J θ none)

/-- the normalized head belief -/
noncomputable def betaB (p0 pm pN : ℝ) (b c : Θ → ℝ) (J : Θ → Option A → ℝ) (θ : Θ) : ℝ :=
  numBc p0 pm pN b c J θ / ∑ θ', numBc p0 pm pN b c J θ'

theorem numBc_eq {p0 pm pN : ℝ} {b c : Θ → ℝ} {J : Θ → Option A → ℝ}
    (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) (hJ : ∀ θ, 0 ≤ J θ none) :
    numBc p0 pm pN b c J = numB p0 pm pN b c J := by
  funext θ
  unfold numBc numB
  rw [min_eq_right (hc θ).2, max_eq_right (hc θ).1, max_eq_right (hJ θ)]

theorem betaB_cont {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) :
    Continuous (fun q : (Θ → ℝ) × (Θ → Option A → ℝ) => betaB p0 pm pN b q.1 q.2) := by
  have hcl : ∀ θ, Continuous fun q : (Θ → ℝ) × (Θ → Option A → ℝ) => max 0 (min 1 (q.1 θ)) :=
    fun θ => continuous_const.max (continuous_const.min ((continuous_apply θ).comp continuous_fst))
  have hJc : ∀ θ, Continuous fun q : (Θ → ℝ) × (Θ → Option A → ℝ) => max 0 (q.2 θ none) :=
    fun θ => continuous_const.max ((continuous_apply none).comp
      ((continuous_apply θ).comp continuous_snd))
  have hnum : ∀ θ, Continuous fun q : (Θ → ℝ) × (Θ → Option A → ℝ) =>
      numBc p0 pm pN b q.1 q.2 θ := fun θ =>
    (continuous_const.mul (continuous_const.add (continuous_const.mul (hcl θ)))).add
      (continuous_const.mul (hJc θ))
  refine continuous_pi fun θ => ?_
  unfold betaB
  refine Continuous.div (hnum θ) (continuous_finset_sum _ fun θ' _ => hnum θ') fun q => ?_
  refine ne_of_gt (lt_of_lt_of_le (show 0 < ∑ θ', b θ' * p0 by
    rw [← Finset.sum_mul, hb.2, one_mul]; exact hp0) (Finset.sum_le_sum fun θ' _ => ?_))
  unfold numBc
  have h1 := hb.1 θ'
  have h2 : 0 ≤ max 0 (min 1 (q.1 θ')) := le_max_left _ _
  have h3 : 0 ≤ max 0 (q.2 θ' none) := le_max_left _ _
  nlinarith [mul_nonneg hpm h2, mul_nonneg hpN h3, mul_nonneg h1 (mul_nonneg hpm h2)]

theorem naiveBelief_simplex_of {x' : Experiment Θ × ℕ} (hZ : ∑ θ, naiveLik E [x'] θ ≠ 0) :
    naiveBelief E [x'] ∈ stdSimplex ℝ Θ := by
  have hnn : ∀ θ, 0 ≤ naiveLik E [x'] θ := fun θ => by
    unfold naiveLik
    exact mul_nonneg ((Infra.prior_simplex E).1 θ) (List.prod_nonneg fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg)
  refine ⟨fun θ => div_nonneg (hnn θ) (Finset.sum_nonneg fun θ _ => hnn θ), ?_⟩
  unfold naiveBelief
  rw [← Finset.sum_div, div_self hZ]

variable (p : PMF ℕ) (N : ℕ)

open Classical in
/-- the head-belief map at `x'`: point mass if `[x']` is revealing, else `betaB` -/
noncomputable def betaSelB (x' : Experiment Θ × ℕ) (c : Θ → ℝ) (J : Θ → Option A → ℝ) : Θ → ℝ :=
  if hr : Revealed [x'] then Pi.single (Classical.choose hr) 1
  else if ∑ θ, naiveLik E [x'] θ = 0 then E.π0
  else betaB (p 0).toReal (prevMass p N).toReal (p N).toReal (naiveBelief E [x']) c J

theorem betaSelB_cont (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) :
    Continuous (fun q : (Θ → ℝ) × (Θ → Option A → ℝ) => betaSelB E p N x' q.1 q.2) := by
  unfold betaSelB
  split_ifs with h1 h2
  · exact continuous_const
  · exact continuous_const
  · exact betaB_cont (ENNReal.toReal_pos hp0 (PMF.apply_ne_top p 0)) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (naiveBelief_simplex_of E h2)

theorem betaSelB_nr {x' : Experiment Θ × ℕ} (hr : ¬ Revealed [x'])
    (hZ : ∑ θ, naiveLik E [x'] θ ≠ 0) (c : Θ → ℝ) (J : Θ → Option A → ℝ) :
    betaSelB E p N x' c J =
      betaB (p 0).toReal (prevMass p N).toReal (p N).toReal (naiveBelief E [x']) c J := by
  unfold betaSelB; rw [dif_neg hr, if_neg hZ]

theorem betaSelB_rev {x' : Experiment Θ × ℕ} {θ : Θ} (hθ : St [x'] = {θ}) (c : Θ → ℝ)
    (J : Θ → Option A → ℝ) : betaSelB E p N x' c J = Pi.single θ 1 := by
  have hr : Revealed [x'] := ⟨θ, hθ⟩
  unfold betaSelB
  rw [dif_pos hr]
  have h1 : St [x'] = {Classical.choose hr} := Classical.choose_spec hr
  have h2 : Classical.choose hr = θ := Finset.singleton_inj.1 (h1.symm.trans hθ)
  rw [h2]

theorem naiveBelief_nonneg' (x' : Experiment Θ × ℕ) (θ : Θ) : 0 ≤ naiveBelief E [x'] θ := by
  by_cases hZ : ∑ θ, naiveLik E [x'] θ = 0
  · unfold naiveBelief; rw [hZ, div_zero]
  · exact (naiveBelief_simplex_of E hZ).1 θ

theorem lpObj_concave (v : ℝ) (b : Θ → ℝ) : ConcaveOn ℝ (LP.jointSet E b) (LP.lpObj E v) := by
  refine ⟨LP.convex_jointSet E b, fun J _ J' _ c d _ _ _ => le_of_eq ?_⟩
  rw [LP.lpObj_add, LP.lpObj_smul, LP.lpObj_smul]; rfl

theorem fp2_exists [Nonempty A] (hp0 : p 0 ≠ 0) (x' : Experiment Θ × ℕ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ) (J : Θ → Option A → ℝ), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧ J ∈ LP.jointSet E (naiveBelief E [x']) ∧
      (∀ a, l a ≠ 0 → a ∈ E.Astar (betaSelB E p N x' c J)) ∧
      (∀ θ, E.uState θ < ∑ a, l a * E.us a → c θ = 1) ∧
      (∀ θ, ∑ a, l a * E.us a < E.uState θ → c θ = 0) ∧
      (∀ J' ∈ LP.jointSet E (naiveBelief E [x']),
        LP.lpObj E (∑ a, l a * E.us a) J' ≤ LP.lpObj E (∑ a, l a * E.us a) J) := by
  have hf : Continuous fun q : ℝ × (Θ → Option A → ℝ) => LP.lpObj E q.1 q.2 := by
    unfold LP.lpObj
    refine continuous_finset_sum _ fun θ _ => continuous_finset_sum _ fun o _ => ?_
    refine (show Continuous fun q : ℝ × (Θ → Option A → ℝ) => q.2 θ o by fun_prop).mul ?_
    cases o with
    | none => simp only [LP.val]; exact continuous_fst
    | some a => simp only [LP.val]; exact continuous_const
  exact FixedPt2.continuation_fixed_point2 E (LP.jointSet E (naiveBelief E [x']))
    ⟨_, LP.concealJ_mem E (naiveBelief_nonneg' E x')⟩ (LP.isCompact_jointSet E _)
    (LP.convex_jointSet E _) (fun v J => LP.lpObj E v J) hf
    (fun v => lpObj_concave E v _) (betaSelB E p N x') (betaSelB_cont E p N hp0 x') E.uState

end Bnd

end SelectiveDisclosure


/-! Jensen's inequality along the sender's adaptive experimentation. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- iterated Bayesian updating along a list of experiment-outcome pairs -/
noncomputable def postList (b : Θ → ℝ) (ext : Hist Θ) : Θ → ℝ :=
  ext.foldl (fun μ x => postOf μ x.1 x.2) b

theorem postList_nil (b : Θ → ℝ) : postList b [] = b := rfl

theorem postList_cons (b : Θ → ℝ) (x : Experiment Θ × ℕ) (ext : Hist Θ) :
    postList b (x :: ext) = postList (postOf b x.1 x.2) ext := rfl

theorem sum_simplex_mul {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) (c : ℝ) : ∑ θ, b θ * c = c := by
  rw [← Finset.sum_mul, hb.2, one_mul]

theorem summable_bdd_pmf {Z : Type*} (q : PMF Z) (φ : Z → ℝ) (C : ℝ) (hC : ∀ z, |φ z| ≤ C) :
    Summable fun z => (q z).toReal * φ z := summable_mul q ⟨C, hC⟩

/-- **Adaptive Jensen inequality** (generic form). Let `G` be bounded on the simplex and concave
under one step of Bayesian updating. If every terminal payoff `F(h ++ ext)` is at most `G` of the
posterior after `ext`, then the expected terminal payoff after at most `k` further experiments
chosen by any sender strategy is at most `G(b)`. -/
theorem adaptive_jensen (σs : SenderStrategy Θ) (t : ℕ) (G : (Θ → ℝ) → ℝ) (CG : ℝ)
    (hGb : ∀ μ ∈ stdSimplex ℝ Θ, |G μ| ≤ CG)
    (hG : ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, probOut μ e s * G (postOf μ e s) ≤ G μ)
    (F : Hist Θ → ℝ) (CF : ℝ) (hF : ∀ x, |F x| ≤ CF) :
    ∀ (k : ℕ) (h : Hist Θ) (b : Θ → ℝ), b ∈ stdSimplex ℝ Θ →
      (∀ ext : Hist Θ, postList b ext ∈ stdSimplex ℝ Θ → F (h ++ ext) ≤ G (postList b ext)) →
      ∑ θ, b θ * expect (σs.addRun θ t k h) F ≤ G b := by
  intro k
  induction k with
  | zero =>
    intro h b hb hterm
    simp only [SenderStrategy.addRun, expect_pure]
    rw [sum_simplex_mul hb]
    have := hterm [] (by rw [postList_nil]; exact hb)
    simpa [postList_nil] using this
  | succ k ih =>
    intro h b hb hterm
    have hFb : Bdd F := ⟨CF, hF⟩
    -- the continuation after choosing `o`
    set φ : Θ → Option (Experiment Θ) → ℝ := fun θ o => expect
      (match o with
        | none => PMF.pure h
        | some σ => (σ θ).bind fun s => σs.addRun θ t k (h ++ [(σ, s)])) F with hφ
    have hφb : ∀ θ o, |φ θ o| ≤ CF := fun θ o => abs_expect_le _ hF
    have hstep : ∀ θ, expect (σs.addRun θ t (k + 1) h) F = expect (σs.next t h) (φ θ) := by
      intro θ
      simp only [SenderStrategy.addRun]
      rw [expect_bind _ _ hFb]
      rfl
    simp_rw [hstep]
    unfold expect
    -- swap the finite sum over states and the series over choices
    have hswap : ∑ θ, b θ * ∑' o, (σs.next t h o).toReal * φ θ o =
        ∑' o, (σs.next t h o).toReal * ∑ θ, b θ * φ θ o := by
      simp_rw [← Summable.tsum_mul_left _ (summable_bdd_pmf _ _ CF (hφb _))]
      rw [← Summable.tsum_finsetSum fun θ _ =>
        (summable_bdd_pmf _ _ CF (hφb θ)).mul_left (b θ)]
      refine tsum_congr fun o => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [hswap]
    -- each choice is bounded by `G b`
    have hchoice : ∀ o, ∑ θ, b θ * φ θ o ≤ G b := by
      intro o
      cases o with
      | none =>
        simp only [hφ, expect_pure]
        rw [sum_simplex_mul hb]
        simpa [postList_nil] using hterm [] (by rw [postList_nil]; exact hb)
      | some σ =>
        set Y : Θ → ℕ → ℝ := fun θ s => expect (σs.addRun θ t k (h ++ [(σ, s)])) F with hYdef
        have hYb : ∀ θ s, |Y θ s| ≤ CF := fun θ s => abs_expect_le _ hF
        have hφσ : ∀ θ, φ θ (some σ) = ∑' s, (σ θ s).toReal * Y θ s := by
          intro θ
          simp only [hφ]
          rw [expect_bind _ _ hFb]
          rfl
        simp_rw [hφσ]
        set P := probOut b σ
        have hP0 : ∀ s, 0 ≤ P s := probOut_nonneg hb σ
        -- swap
        have hsw : ∑ θ, b θ * ∑' s, (σ θ s).toReal * Y θ s =
            ∑' s, ∑ θ, b θ * ((σ θ s).toReal * Y θ s) := by
          simp_rw [← Summable.tsum_mul_left _ (summable_bdd_pmf _ _ CF (hYb _))]
          rw [Summable.tsum_finsetSum fun θ _ =>
            (summable_bdd_pmf _ _ CF (hYb θ)).mul_left (b θ)]
        rw [hsw]
        -- each outcome
        have hterm_s : ∀ s, ∑ θ, b θ * ((σ θ s).toReal * Y θ s) ≤ P s * G (postOf b σ s) := by
          intro s
          have hre : ∑ θ, b θ * ((σ θ s).toReal * Y θ s) =
              P s * ∑ θ, postOf b σ s θ * Y θ s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun θ _ => ?_
            rw [← mul_assoc, ← probOut_mul_postOf hb σ s θ]
            ring
          rw [hre]
          by_cases hPs : P s = 0
          · rw [hPs, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (hP0 s)
            refine ih (h ++ [(σ, s)]) (postOf b σ s) (postOf_simplex hb hPs) fun ext hext => ?_
            have := hterm ((σ, s) :: ext) (by rw [postList_cons]; exact hext)
            rw [postList_cons] at this
            simpa [List.append_assoc] using this
        have hsum1 : Summable fun s => ∑ θ, b θ * ((σ θ s).toReal * Y θ s) :=
          summable_sum fun θ _ => (summable_bdd_pmf _ _ CF (hYb θ)).mul_left (b θ)
        have hsum2 : Summable fun s => P s * G (postOf b σ s) := by
          refine Summable.of_norm_bounded ((summable_probOut b σ).mul_right CG) fun s => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 s)]
          by_cases hPs : P s = 0
          · simp [P, hPs]
          · exact mul_le_mul_of_nonneg_left (hGb _ (postOf_simplex hb hPs)) (hP0 s)
        exact (hsum1.tsum_le_tsum hterm_s hsum2).trans (hG b hb σ)
    have hbound : ∀ o, |∑ θ, b θ * φ θ o| ≤ CF := by
      intro o
      calc |∑ θ, b θ * φ θ o| ≤ ∑ θ, |b θ * φ θ o| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ θ, b θ * CF := Finset.sum_le_sum fun θ _ => by
            rw [abs_mul, abs_of_nonneg (hb.1 θ)]
            exact mul_le_mul_of_nonneg_left (hφb θ o) (hb.1 θ)
        _ = CF := sum_simplex_mul hb CF
    calc ∑' o, (σs.next t h o).toReal * ∑ θ, b θ * φ θ o
        ≤ ∑' o, (σs.next t h o).toReal * G b :=
          (summable_bdd_pmf _ _ CF hbound).tsum_le_tsum
            (fun o => mul_le_mul_of_nonneg_left (hchoice o) ENNReal.toReal_nonneg)
            ((pmf_summable_toReal _).mul_right _)
      _ = G b := by rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

theorem abs_cavU_le [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    |E.cavU μ| ≤ usBound E := by
  obtain ⟨σ, -, hσ⟩ := cavU_attained E hμ
  have h1 : E.cavU μ ≤ usBound E := hσ ▸ expUBar_le_bound E σ
  have h2 : E.uBar μ ≤ E.cavU μ := uBar_le_cavU E hμ
  have h3 := abs_uBar_le E μ
  rw [abs_le] at h3 ⊢
  exact ⟨by linarith, h1⟩

/-- **Adaptive Jensen inequality for the commitment value.** If every terminal payoff after the
history `h` is at most the commitment value at the corresponding posterior, then for every sender
strategy the expected terminal payoff, under the belief `b` at `h`, is at most `cavU(b)`. -/
theorem contValue_le_cavU [Nonempty A] (E : Environment Θ A) (σs : SenderStrategy Θ) (t k : ℕ)
    (h : Hist Θ) (F : Hist Θ → ℝ) (CF : ℝ) (hF : ∀ x, |F x| ≤ CF) (b : Θ → ℝ)
    (hb : b ∈ stdSimplex ℝ Θ)
    (hterm : ∀ ext : Hist Θ, postList b ext ∈ stdSimplex ℝ Θ →
      F (h ++ ext) ≤ E.cavU (postList b ext)) :
    ∑ θ, b θ * expect (σs.addRun θ t k h) F ≤ E.cavU b :=
  adaptive_jensen σs t E.cavU (usBound E) (fun μ hμ => abs_cavU_le E hμ)
    (fun μ hμ e => cavU_jensen E hμ e) F CF hF k h b hb hterm

end Infra

end SelectiveDisclosure


/-! Belief-level continuation bound: if every receiver set reachable after an extension `ext` of
`h` is worth at most `G` of the posterior along `ext`, and `G` is a bounded function satisfying
Jensen's inequality for every experiment, any sender strategy's continuation value is at most
`G b`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem postList_simplex : ∀ (ext : Hist Θ) (b : Θ → ℝ), b ∈ stdSimplex ℝ Θ →
    (∃ θ, b θ ≠ 0 ∧ ∀ x ∈ ext, x.1 θ x.2 ≠ 0) → postList b ext ∈ stdSimplex ℝ Θ := by
  intro ext
  induction ext with
  | nil => intro b hb _; simpa [postList_nil] using hb
  | cons x ext ih =>
    intro b hb ⟨θ, hθ, hx⟩
    rw [postList_cons]
    have hbpos : 0 < b θ := lt_of_le_of_ne (hb.1 θ) (Ne.symm hθ)
    have hxpos : 0 < (x.1 θ x.2).toReal :=
      ENNReal.toReal_pos (hx x (by simp)) (PMF.apply_ne_top _ _)
    have hP : 0 < probOut b x.1 x.2 := by
      unfold probOut
      exact lt_of_lt_of_le (mul_pos hbpos hxpos) (Finset.single_le_sum
        (f := fun θ => b θ * (x.1 θ x.2).toReal)
        (fun θ _ => mul_nonneg (hb.1 θ) ENNReal.toReal_nonneg) (Finset.mem_univ θ))
    refine ih _ (postOf_simplex hb hP.ne') ⟨θ, ?_, fun y hy => hx y (by simp [hy])⟩
    unfold postOf
    exact (div_pos (mul_pos hbpos hxpos) hP).ne'

theorem expect_congr_support {X : Type*} (q : PMF X) {f g : X → ℝ}
    (h : ∀ x, q x ≠ 0 → f x = g x) : expect q f = expect q g := by
  unfold expect
  refine tsum_congr fun x => ?_
  by_cases hx : q x = 0
  · simp [hx]
  · rw [h x hx]

/-- **Belief-level continuation bound.** -/
theorem contValueExp_le_G (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ)
    (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ) (hb : b ∈ stdSimplex ℝ Θ)
    (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0)
    (G : (Θ → ℝ) → ℝ) (CG : ℝ) (hGb : ∀ μ ∈ stdSimplex ℝ Θ, |G μ| ≤ CG)
    (hG : ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, probOut μ e s * G (postOf μ e s) ≤ G μ)
    (hterm : ∀ (ext : Hist Θ) (D : Finset ℕ), (h ++ ext).length ≤ t + 1 →
      (∃ θ, b θ ≠ 0 ∧ ∀ x ∈ h ++ ext, x.1 θ x.2 ≠ 0) → postList b ext ∈ stdSimplex ℝ Θ →
      recvValue E α (disclosed (h ++ ext) D) ≤ G (postList b ext)) :
    contValueExp E σs α t h b ≤ G b := by
  classical
  set k := t + 1 - h.length
  let C : Hist Θ → Prop := fun hs => h <+: hs ∧ hs.length ≤ t + 1 ∧
    ∃ θ, b θ ≠ 0 ∧ ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  let F : Hist Θ → ℝ := fun hs =>
    if C hs then expect (σs.contDisc t hs) (recvValue E α) else -CG
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGb b hb)
  have hF : ∀ x, |F x| ≤ max (usBound E) CG := by
    intro x
    simp only [F]
    split_ifs
    · exact (abs_expect_le _ (abs_recvValue_le E α)).trans (le_max_left _ _)
    · rw [abs_neg, abs_of_nonneg hCG]; exact le_max_right _ _
  have hstep : contValueExp E σs α t h b = ∑ θ, b θ * expect (σs.addRun θ t k h) F := by
    unfold contValueExp
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases hθ : b θ = 0
    · simp [hθ]
    congr 1
    unfold SenderStrategy.contExp
    rw [expect_bind _ _ (bdd_recvValue E α)]
    refine expect_congr_support _ fun hs hhs => ?_
    obtain ⟨h1, h2, h3⟩ := addRun_support σs θ t _ h hs hhs
    have hC : C hs := ⟨h1, by omega, θ, hθ, h3 (hpos θ hθ)⟩
    simp only [F, if_pos hC]
  rw [hstep]
  refine adaptive_jensen σs t G CG hGb hG F _ hF k h b hb fun ext hext => ?_
  simp only [F]
  split_ifs with hC
  · refine expect_le_of_support _ (bdd_recvValue E α) fun h' hh => ?_
    unfold SenderStrategy.contDisc at hh
    rw [← PMF.mem_support_iff, PMF.support_map] at hh
    obtain ⟨D, -, rfl⟩ := hh
    exact hterm ext D hC.2.1 hC.2.2 hext
  · have := hGb _ hext
    rw [abs_le] at this
    linarith [this.1]

end Infra

end SelectiveDisclosure


/-! Bounded support: naive posteriors along extensions, and every designed off-path value is at
most the recommendation value `lpVal(v₀(x'), π̂_hs)` of the sender's own history `hs`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)

theorem naiveLik_nonneg' (h : Hist Θ) (θ : Θ) : 0 ≤ naiveLik E h θ := by
  unfold naiveLik
  exact mul_nonneg ((Infra.prior_simplex E).1 θ) (List.prod_nonneg fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg)

theorem naiveLik_snoc' (h : Hist Θ) (y : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E (h ++ [y]) θ = naiveLik E h θ * (y.1 θ y.2).toReal := by
  simp [naiveLik, List.map_append, List.prod_append, mul_assoc]

theorem naiveLik_append (h ext : Hist Θ) (θ : Θ) :
    naiveLik E (h ++ ext) θ = naiveLik E h θ * (ext.map fun x => ((x.1 θ) x.2).toReal).prod := by
  simp [naiveLik, List.map_append, List.prod_append, mul_assoc]

theorem sum_naiveLik_ne_of_append {h ext : Hist Θ} (hZ : ∑ θ, naiveLik E (h ++ ext) θ ≠ 0) :
    ∑ θ, naiveLik E h θ ≠ 0 := by
  intro h0
  have hz : ∀ θ, naiveLik E h θ = 0 := fun θ =>
    (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => naiveLik_nonneg' E h θ).1 h0 θ (Finset.mem_univ θ)
  apply hZ
  simp [naiveLik_append, hz]

theorem postOf_naive {h : Hist Θ} {y : Experiment Θ × ℕ}
    (hZ : ∑ θ, naiveLik E (h ++ [y]) θ ≠ 0) :
    postOf (naiveBelief E h) y.1 y.2 = naiveBelief E (h ++ [y]) := by
  have hZ0 := sum_naiveLik_ne_of_append E hZ
  funext θ
  unfold postOf naiveBelief
  simp only [naiveLik_snoc']
  rw [div_mul_eq_mul_div]
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hZ0]

theorem postList_naive : ∀ (ext h : Hist Θ), ∑ θ, naiveLik E (h ++ ext) θ ≠ 0 →
    postList (naiveBelief E h) ext = naiveBelief E (h ++ ext) := by
  intro ext
  induction ext with
  | nil => intro h _; simp [postList_nil]
  | cons y ext ih =>
    intro h hZ
    have hZ1 : ∑ θ, naiveLik E (h ++ [y]) θ ≠ 0 :=
      sum_naiveLik_ne_of_append E (ext := ext) (by simpa [List.append_assoc] using hZ)
    rw [postList_cons, postOf_naive E hZ1, ih _ (by simpa [List.append_assoc] using hZ)]
    simp [List.append_assoc]

theorem sum_naiveLik_pos {h : Hist Θ} (hS : (St h).Nonempty) : 0 < ∑ θ, naiveLik E h θ := by
  obtain ⟨θ, hθ⟩ := hS
  exact lt_of_lt_of_le (naiveLik_pos E h θ (mem_St.1 hθ))
    (Finset.single_le_sum (fun θ _ => naiveLik_nonneg' E h θ) (Finset.mem_univ θ))

theorem naiveBelief_simplex' {h : Hist Θ} (hS : (St h).Nonempty) :
    naiveBelief E h ∈ stdSimplex ℝ Θ := by
  have hZ := sum_naiveLik_pos E hS
  refine ⟨fun θ => div_nonneg (naiveLik_nonneg' E h θ) hZ.le, ?_⟩
  unfold naiveBelief
  rw [← Finset.sum_div, div_self hZ.ne']

theorem mem_St_of_naiveBelief {h : Hist Θ} {θ : Θ} (hθ : naiveBelief E h θ ≠ 0) : θ ∈ St h := by
  rw [mem_St]
  intro x hx h0
  apply hθ
  unfold naiveBelief naiveLik
  rw [List.prod_eq_zero (List.mem_map.2 ⟨x, hx, by simp [h0]⟩)]
  simp

variable (N : ℕ) (v0 : Experiment Θ × ℕ → ℝ)

/-- **Designed values are below the recommendation value.** -/
theorem RtB_le_lpVal [Nonempty A] {x' : Experiment Θ × ℕ} {r : Hist Θ}
    (hlen : (x' :: r).length ≤ N + 1) (hS : (St (x' :: r)).Nonempty) (D : Finset ℕ) :
    RtB E N v0 (disclosed (x' :: r) D) ≤ LP.lpVal E (v0 x') (naiveBelief E (x' :: r)) := by
  set q := naiveBelief E (x' :: r)
  have hq := naiveBelief_simplex' E hS
  have hdl := disclosed_length_le (x' :: r) D
  have hhead : ∃ g, disclosed (x' :: r) D = x' :: g := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := hhead
  by_cases h1 : (disclosed (x' :: r) D).length = 1
  · unfold RtB
    rw [if_pos h1, hg]
    exact LP.v_le_lpVal E _ hq
  by_cases h2 : (disclosed (x' :: r) D).length = N + 1
  · have hfull := (disclosed_full (show (disclosed (x' :: r) D).length = (x' :: r).length by
      omega)).1
    unfold RtB
    rw [if_neg h1, if_pos h2, hfull]
    exact LP.uBar_le_lpVal E _ hq
  rw [RtB_partial E N v0 h1 h2]
  have hSR : (St (disclosed (x' :: r) D)).Nonempty := hS.mono (St_disclosed _ D)
  calc E.uState (thG E (disclosed (x' :: r) D))
      = ∑ θ, q θ * E.uState (thG E (disclosed (x' :: r) D)) := by
        rw [← Finset.sum_mul, hq.2, one_mul]
    _ ≤ ∑ θ, q θ * max (E.uState θ) (v0 x') := by
        refine Finset.sum_le_sum fun θ _ => ?_
        by_cases hθ : q θ = 0
        · simp [hθ]
        refine mul_le_mul_of_nonneg_left ((thG_le E hSR ?_).trans (le_max_left _ _)) (hq.1 θ)
        exact St_disclosed _ D (mem_St_of_naiveBelief E hθ)
    _ ≤ LP.lpVal E (v0 x') q := LP.sum_max_le_lpVal E _ hq

end Bnd

end SelectiveDisclosure


/-! Bounded support: type `N`'s deviation bound at an off-path experimenting node. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (p : PMF ℕ) (N : ℕ) (σE : Experiment Θ)
  (lx : Experiment Θ × ℕ → PMF A) (cc : Experiment Θ × ℕ → Θ → ℝ)
  (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- **Type `N`'s deviation bound.** At an off-path experimenting node `(N, x' :: r)` with sender
belief `π̂`, no sender strategy earns more than `lpVal(v₀(x'), π̂)`. -/
theorem typeN_dev_le [Nonempty A] (hA1 : E.Assumption1) (hpN : p N ≠ 0)
    (hmax : ∀ t, N < t → p t = 0) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {r : Hist Θ}
    (hlen : (x' :: r).length ≤ N + 1) (hS : (St (x' :: r)).Nonempty) (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αB E p N σE lx cc Jf th0) N (x' :: r) (naiveBelief E (x' :: r)) ≤
      LP.lpVal E (v0L E lx x') (naiveBelief E (x' :: r)) := by
  refine contValueExp_le_G E _ σs' N (x' :: r) hlen _ (naiveBelief_simplex' E hS)
    (fun θ hθ => mem_St.1 (mem_St_of_naiveBelief E hθ)) (LP.lpVal E (v0L E lx x'))
    (usBound E + |v0L E lx x'|) (fun μ hμ => LP.abs_lpVal_le E _ hμ)
    (fun μ hμ e => LP.lpVal_jensen E _ hμ e) ?_
  rintro ext D hl ⟨θ, -, hθ⟩ -
  have hSe : (St (x' :: r ++ ext)).Nonempty := ⟨θ, mem_St.2 hθ⟩
  rw [postList_naive E ext _ (sum_naiveLik_pos E hSe).ne']
  have hne := recv_nonempty_of p hpN (by simp) hl (mem_St.2 hθ) D
  have hd : ∃ g, disclosed (x' :: r ++ ext) D = x' :: g := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := hd
  rw [hg] at hne ⊢
  rw [RB_off E p N σE lx cc Jf th0 hA1 hpN hmax hx hne, ← hg]
  exact RtB_le_lpVal E N (v0L E lx) (r := r ++ ext) hl hSe D

end Bnd

end SelectiveDisclosure


/-! Bounded support: the equilibrium continuation of type `N` after an LP-recommendation
experiment (the chain of uninformative experiments, then disclosure of all or nothing). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]

theorem addRun_unifs (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (k : ℕ) (pre : Hist Θ), (∀ j, j < k → G.next t (pre ++ List.replicate j (unifE, 0)) =
      PMF.pure (some unifE)) → G.addRun θ t k pre = PMF.pure (pre ++ List.replicate k (unifE, 0)) := by
  intro k
  induction k with
  | zero => intro pre _; simp [SenderStrategy.addRun]
  | succ k ih =>
    intro pre hn
    have h0 := hn 0 (by omega)
    simp only [List.replicate_zero, List.append_nil] at h0
    simp only [SenderStrategy.addRun, h0, PMF.pure_bind]
    have hu : (unifE : Experiment Θ) θ = PMF.pure 0 := rfl
    rw [hu, PMF.pure_bind, ih (pre ++ [(unifE, 0)]) (fun j hj => by
      rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
      exact hn (j + 1) (by omega))]
    rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]

theorem addRun_step (G : SenderStrategy Θ) (θ : Θ) (t k : ℕ) {h : Hist Θ} {e : Experiment Θ}
    (hn : G.next t h = PMF.pure (some e)) :
    G.addRun θ t (k + 1) h = (e θ).bind fun s => G.addRun θ t k (h ++ [(e, s)]) := by
  simp only [SenderStrategy.addRun, hn, PMF.pure_bind]

variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem offHead_append {h : Hist Θ} (ho : OffHead σE h) (l : Hist Θ) : OffHead σE (h ++ l) := by
  obtain ⟨y, r, rfl, hy⟩ := ho
  exact ⟨y, r ++ l, rfl, hy⟩

theorem addRun_chainB (θ : Θ) (k : ℕ) {pre : Hist Θ} (ho : OffHead σE pre)
    (hc : chainOut (ejAt E Jf) pre ≠ none) :
    (sigB E N σE v0 cc Jf th0).addRun θ N k pre = PMF.pure (pre ++ List.replicate k (unifE, 0)) :=
  addRun_unifs _ θ N k pre fun j _ => nextB_chain E N σE Jf (offHead_append σE ho _)
    (by rw [chainOut_unifs]; exact hc)

/-- disclosure at a full-length chain -/
theorem discB_fullchain {hs : Hist Θ} (ho : OffHead σE hs) (hlen : hs.length = N + 1) {s : ℕ}
    (hc : chainOut (ejAt E Jf) hs = some s) {z : Experiment Θ × ℕ} (hz : z.1 ≠ revE)
    (hl : hs.getLast? = some z) :
    discB E N σE v0 cc Jf th0 N hs =
      if odecode (A := A) Θ s = none then PMF.pure ∅ else PMF.pure (Finset.Icc 1 (hs.length - 1)) := by
  have hnd := not_desA_of_last E N σE v0 hz hl
  unfold discB
  rw [if_neg (not_not.2 ho), if_pos rfl, dif_neg hnd, if_pos ⟨hlen, by rw [hc]; simp⟩, hc]
  rfl

/-- the chain after the recommendation experiment at `h` with outcome `s` -/
noncomputable def chainH (h : Hist Θ) (s : ℕ) : Hist Θ :=
  h ++ [(ejAt E Jf h, s)] ++ List.replicate (N - h.length) (unifE, 0)

theorem chainH_length {h : Hist Θ} (hlen : h.length ≤ N) (s : ℕ) :
    (chainH E N Jf h s).length = N + 1 := by
  simp [chainH]; omega

theorem chainH_last (h : Hist Θ) (s : ℕ) : ∃ z, (chainH E N Jf h s).getLast? = some z ∧ z.1 ≠ revE := by
  unfold chainH
  rcases Nat.eq_zero_or_pos (N - h.length) with h0 | h0
  · rw [h0]
    exact ⟨(ejAt E Jf h, s), by simp, ejE_ne_revE E _ _⟩
  · obtain ⟨k, hk⟩ : ∃ k, N - h.length = k + 1 := ⟨N - h.length - 1, by omega⟩
    rw [hk, List.replicate_succ', ← List.append_assoc]
    exact ⟨(unifE, 0), by simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or],
      unifE_ne_revE E⟩

theorem chainOut_chainH {h : Hist Θ} (hne : h ≠ []) (s : ℕ) :
    chainOut (ejAt E Jf) (chainH E N Jf h s) = some s := by
  unfold chainH
  rw [chainOut_unifs, chainOut_snoc_ejAt E Jf hne]

/-- **The equilibrium continuation of type `N`** at an off-path non-revealed non-chain node. -/
theorem contExp_ejB (θ : Θ) {h : Hist Θ} (ho : OffHead σE h) (hc : chainOut (ejAt E Jf) h = none)
    (hr : ¬ Revealed h) (hlen : h.length ≤ N) :
    (sigB E N σE v0 cc Jf th0).contExp θ N h = (ejAt E Jf h θ).bind fun s =>
      PMF.pure (disclosed (chainH E N Jf h s)
        (if odecode (A := A) Θ s = none then ∅ else Finset.Icc 1 N)) := by
  have hne : h ≠ [] := by obtain ⟨y, r, rfl, -⟩ := ho; simp
  unfold SenderStrategy.contExp
  have hk : N + 1 - h.length = (N - h.length) + 1 := by omega
  rw [hk, addRun_step _ θ N _ (nextB_N_ej E N σE Jf ho hc hr), PMF.bind_bind]
  congr 1
  funext s
  rw [addRun_chainB E N σE v0 cc Jf th0 θ _ (offHead_append σE ho _)
    (by rw [chainOut_snoc_ejAt E Jf hne]; simp), PMF.pure_bind]
  unfold SenderStrategy.contDisc
  obtain ⟨z, hz1, hz2⟩ := chainH_last E N Jf h s
  have hd := discB_fullchain E N σE v0 cc Jf th0
    (show OffHead σE (chainH E N Jf h s) by unfold chainH; rw [List.append_assoc]; exact offHead_append σE ho _)
    (chainH_length E N Jf hlen s) (chainOut_chainH E N Jf hne s) hz2 hz1
  change ((sigB E N σE v0 cc Jf th0).disclose N (chainH E N Jf h s)).map _ = _
  show (discB E N σE v0 cc Jf th0 N (chainH E N Jf h s)).map _ = _
  rw [hd, chainH_length E N Jf hlen s]
  split_ifs <;> rw [PMF.pure_map] <;> rfl

end Bnd

end SelectiveDisclosure


/-! Bounded support: type `N`'s equilibrium continuation value at an off-path node is at least the
objective of the recommendation joint it uses. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (Jf : Hist Θ → Θ → Option A → ℝ)

theorem naiveLik_chainH {h : Hist Θ} (hJ : Jf h ∈ LP.jointSet E (naiveBelief E h))
    (hZ : 0 < ∑ θ, naiveLik E h θ) (o : Option A) (θ : Θ) :
    naiveLik E (chainH E N Jf h (ocode Θ o)) θ = (∑ θ, naiveLik E h θ) * Jf h θ o := by
  set Z := ∑ θ, naiveLik E h θ
  have h1 : naiveLik E (chainH E N Jf h (ocode Θ o)) θ =
      naiveLik E h θ * (ejAt E Jf h θ (ocode Θ o)).toReal := by
    unfold chainH
    rw [List.append_assoc, naiveLik_append]
    simp [unifE, PMF.pure_apply]
  rw [h1]
  rcases (naiveLik_nonneg' E h θ).lt_or_eq with hpos | hzero
  · have hb : 0 < naiveBelief E h θ := div_pos hpos hZ
    rw [show ejAt E Jf h θ (ocode Θ o) = _ from ejE_apply_ocode hb (hJ.1 θ) (hJ.2.1 θ) o,
      ENNReal.toReal_ofReal (div_nonneg (hJ.1 θ o) hb.le)]
    have hnb : naiveBelief E h θ = naiveLik E h θ / Z := rfl
    rw [hnb]
    field_simp
  · have hb : naiveBelief E h θ = 0 := by
      show naiveLik E h θ / Z = 0; rw [← hzero, zero_div]
    have hJo : Jf h θ o = 0 :=
      le_antisymm (hb ▸ LP.jointSet_bound E hJ θ o) (hJ.1 θ o)
    rw [← hzero, hJo]; ring

theorem naiveBelief_chainH {h : Hist Θ} (hJ : Jf h ∈ LP.jointSet E (naiveBelief E h))
    (hZ : 0 < ∑ θ, naiveLik E h θ) {o : Option A} (hm : 0 < LP.mass (Jf h) o) :
    naiveBelief E (chainH E N Jf h (ocode Θ o)) = fun θ => Jf h θ o / LP.mass (Jf h) o := by
  funext θ
  unfold naiveBelief
  simp only [naiveLik_chainH E N Jf hJ hZ o]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hZ.ne']
  rfl

theorem astar_of_obedient {J : Θ → Option A → ℝ} (hJ : LP.Obedient E J) {a : A}
    (hm : 0 < LP.mass J (some a)) : a ∈ E.Astar (fun θ => J θ (some a) / LP.mass J (some a)) := by
  intro a'
  unfold Environment.recvPayoff
  have h := hJ a a'
  have e : ∀ c : A, ∑ θ, J θ (some a) / LP.mass J (some a) * E.ur θ c =
      (∑ θ, J θ (some a) * E.ur θ c) / LP.mass J (some a) := by
    intro c; rw [Finset.sum_div]; congr 1; ext θ; ring
  rw [e, e, div_le_div_iff_of_pos_right hm]
  have : ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') =
      ∑ θ, J θ (some a) * E.ur θ a - ∑ θ, J θ (some a) * E.ur θ a' := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext θ; ring
  linarith

end Bnd

end SelectiveDisclosure


/-! Bounded support: type `N`'s equilibrium continuation value at an off-path non-revealed node. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (p : PMF ℕ) (N : ℕ) (σE : Experiment Θ)
  (lx : Experiment Θ × ℕ → PMF A) (cc : Experiment Θ × ℕ → Θ → ℝ)
  (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

theorem chainH_cons (x' : Experiment Θ × ℕ) (r : Hist Θ) (s : ℕ) :
    chainH E N Jf (x' :: r) s =
      x' :: (r ++ [(ejAt E Jf (x' :: r), s)] ++ List.replicate (N - (x' :: r).length) (unifE, 0)) := by
  simp [chainH]

/-- **Type `N`'s equilibrium value** at an off-path non-revealed non-chain node is at least the
objective of the joint `Jf h`. -/
theorem eqN_ge [Nonempty A] (hA1 : E.Assumption1) (hpN : p N ≠ 0) (hmax : ∀ t, N < t → p t = 0)
    {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {r : Hist Θ}
    (hc : chainOut (ejAt E Jf) (x' :: r) = none) (hr : ¬ Revealed (x' :: r))
    (hlen : (x' :: r).length ≤ N) (hS : (St (x' :: r)).Nonempty)
    (hJ : Jf (x' :: r) ∈ LP.jointSet E (naiveBelief E (x' :: r))) :
    LP.lpObj E (v0L E lx x') (Jf (x' :: r)) ≤
      contValueExp E (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) N (x' :: r)
        (naiveBelief E (x' :: r)) := by
  set h := x' :: r with hh
  set J := Jf h
  set b := naiveBelief E h
  have hZ := sum_naiveLik_pos E hS
  have hN1 : 1 ≤ N := by simp [hh] at hlen; omega
  have hbd : Bdd (recvValue E (αB E p N σE lx cc Jf th0)) := bdd_recvValue E _
  set D : ℕ → Finset ℕ := fun s => if odecode (A := A) Θ s = none then ∅ else Finset.Icc 1 N
  set V : Option A → ℝ := fun o =>
    recvValue E (αB E p N σE lx cc Jf th0) (disclosed (chainH E N Jf h (ocode Θ o)) (D (ocode Θ o)))
  -- per-state continuation value
  have hA : ∀ θ, 0 < b θ → expect ((GB E N σE lx cc Jf th0).contExp θ N h)
      (recvValue E (αB E p N σE lx cc Jf th0)) = ∑ o, (J θ o / b θ) * V o := by
    intro θ hbθ
    rw [show (GB E N σE lx cc Jf th0).contExp θ N h = _ from
      contExp_ejB E N σE (v0L E lx) cc Jf th0 θ (offHead_cons σE hx r) hc hr hlen,
      expect_bind _ _ hbd]
    simp only [expect_pure]
    have hw : (∀ o, 0 ≤ J θ o / b θ) ∧ ∑ o, J θ o / b θ = 1 :=
      ⟨fun o => div_nonneg (hJ.1 θ o) hbθ.le, by rw [← Finset.sum_div, hJ.2.1 θ, div_self hbθ.ne']⟩
    show expect ((vecPMF fun o => J θ o / b θ).map (ocode Θ)) _ = _
    rw [expect_map _ _ ⟨usBound E, fun s => abs_recvValue_le E _ _⟩, expect_fintype]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [vecPMF_apply hw, ENNReal.toReal_ofReal (hw.1 o)]
    rfl
  have hb : b ∈ stdSimplex ℝ Θ := naiveBelief_simplex' E hS
  have hJ0 : ∀ θ o, b θ = 0 → J θ o = 0 := fun θ o h0 =>
    le_antisymm (h0 ▸ LP.jointSet_bound E hJ θ o) (hJ.1 θ o)
  have hB : contValueExp E (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) N h b =
      ∑ θ, ∑ o, J θ o * V o := by
    unfold contValueExp
    refine Finset.sum_congr rfl fun θ _ => ?_
    rcases (hb.1 θ).lt_or_eq with hpos | hzero
    · rw [hA θ hpos, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      field_simp
    · rw [← hzero, zero_mul]
      exact (Finset.sum_eq_zero fun o _ => by rw [hJ0 θ o hzero.symm, zero_mul]).symm
  have hlenC : ∀ s, (chainH E N Jf h s).length = N + 1 := chainH_length E N Jf hlen
  have hVn : V none = v0L E lx x' := by
    simp only [V, D, odecode_ocode, if_true]
    rw [chainH_cons, disclosed_empty]
    exact RB_head E p N σE lx cc Jf th0 hx
  have hVs : ∀ θ a, J θ (some a) ≠ 0 → E.us a ≤ V (some a) := by
    intro θ a hθa
    have hm : 0 < LP.mass J (some a) := lt_of_lt_of_le (lt_of_le_of_ne (hJ.1 θ _) (Ne.symm hθa))
      (Finset.single_le_sum (f := fun θ => J θ (some a)) (fun θ _ => hJ.1 θ _) (Finset.mem_univ θ))
    have hnb := naiveBelief_chainH E N Jf hJ hZ hm
    have hD : D (ocode Θ (some a)) = Finset.Icc 1 ((chainH E N Jf h (ocode Θ (some a))).length - 1) := by
      simp only [D, odecode_ocode, reduceCtorEq, if_false]
      rw [hlenC]; rfl
    have hdisc : disclosed (chainH E N Jf h (ocode Θ (some a))) (D (ocode Θ (some a))) =
        chainH E N Jf h (ocode Θ (some a)) := by rw [hD]; exact disclosed_all_eq _
    have hθS : θ ∈ St (chainH E N Jf h (ocode Θ (some a))) := by
      refine mem_St_of_naiveBelief E ?_
      rw [hnb]; exact div_ne_zero hθa hm.ne'
    have hne := recv_nonempty_of p hpN (by simp [chainH]) (hlenC _).le hθS (D (ocode Θ (some a)))
    rw [hdisc] at hne
    simp only [V]
    rw [hdisc]
    rw [chainH_cons] at hne ⊢
    rw [RB_off E p N σE lx cc Jf th0 hA1 hpN hmax hx hne, ← chainH_cons]
    unfold RtB
    rw [if_neg (by rw [hlenC]; omega), if_pos (hlenC _), hnb]
    exact us_le_uBar E (astar_of_obedient E hJ.2.2 hm)
  rw [hB]
  unfold LP.lpObj
  refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun o _ => ?_
  by_cases h0 : J θ o = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (hJ.1 θ o)
  cases o with
  | none => rw [hVn]; rfl
  | some a => exact hVs θ a h0

end Bnd

end SelectiveDisclosure


/-! Bounded support: disclosure optimality by designed values (part 1: tools). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]

theorem chainR_spec (ej : Hist Θ → Experiment Θ) : ∀ (l : List (Experiment Θ × ℕ)) (s : ℕ),
    chainR ej l = some s → ∃ k rest, rest ≠ [] ∧
      l = List.replicate k (unifE, 0) ++ (ej rest.reverse, s) :: rest := by
  intro l
  induction l with
  | nil => intro s h; simp [chainR] at h
  | cons y rest ih =>
    intro s h
    simp only [chainR] at h
    split_ifs at h with h1 h2
    · obtain ⟨k, rest', hr, hl⟩ := ih s h
      exact ⟨k + 1, rest', hr, by rw [hl, h1, List.replicate_succ]; rfl⟩
    · obtain rfl := Option.some.inj h
      exact ⟨0, rest, h2.1, by rw [← h2.2]; rfl⟩

theorem chainOut_spec {ej : Hist Θ → Experiment Θ} {hs : Hist Θ} {s : ℕ}
    (h : chainOut ej hs = some s) :
    ∃ h' k, h' ≠ [] ∧ hs = h' ++ [(ej h', s)] ++ List.replicate k (unifE, 0) := by
  obtain ⟨k, rest, hr, hl⟩ := chainR_spec ej hs.reverse s h
  refine ⟨rest.reverse, k, by simpa using hr, ?_⟩
  have := congrArg List.reverse hl
  rw [List.reverse_reverse] at this
  rw [this]
  simp

variable (E : Environment Θ A)

theorem naiveBelief_single_of {h : Hist Θ} {θ : Θ} (hθ : St h = {θ}) :
    naiveBelief E h = Pi.single θ 1 := by
  have hS : (St h).Nonempty := by rw [hθ]; simp
  refine simplex_single ⟨naiveBelief_simplex' E hS, fun θ' h' => ?_⟩
  rw [← hθ]; exact mem_St_of_naiveBelief E h'

variable (N : ℕ) (v0 : Experiment Θ × ℕ → ℝ)

theorem argB_max (y : Experiment Θ × ℕ) (r : Hist Θ) (D : Finset ℕ) :
    RtB E N v0 (disclosed (y :: r) D) ≤ RtB E N v0 (disclosed (y :: r) (argB E N v0 (y :: r))) := by
  rw [disclosed_inter]
  have hD : D ∩ Finset.Icc 1 ((y :: r).length - 1) ∈ (Finset.Icc 1 ((y :: r).length - 1)).powerset :=
    Finset.mem_powerset.2 Finset.inter_subset_right
  unfold argB
  split_ifs with h
  · rw [disclosed_empty]
    have : RtB E N v0 [y] = vOf v0 (y :: r) := by simp [RtB, vOf]
    rw [this]; exact h _ hD
  · exact (Classical.choose_spec ((Finset.Icc 1 ((y :: r).length - 1)).powerset.exists_max_image
      (fun D => RtB E N v0 (disclosed (y :: r) D)) ⟨∅, Finset.empty_mem_powerset _⟩)).2 _ hD

/-- the designed value of a revealed set `x' :: r` (`r ≠ []`) is `u(θ)` -/
theorem RtB_revealed {x' : Experiment Θ × ℕ} {r : Hist Θ} (hr : r ≠ [])
    (hlen : (x' :: r).length ≤ N + 1) {θ : Θ} (hθ : St (x' :: r) = {θ}) :
    RtB E N v0 (x' :: r) = E.uState θ := by
  unfold RtB
  rw [if_neg (by simpa using hr)]
  split_ifs with h2
  · rw [naiveBelief_single_of E hθ]; rfl
  · exact congrArg E.uState (thG_of_single E hθ)

end Bnd

end SelectiveDisclosure


/-! Bounded support: disclosure optimality by designed values (part 2). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- every designed value at a revealed history is at most `max(u(θ), v₀)` -/
theorem RtB_le_max {x' : Experiment Θ × ℕ} {r : Hist Θ} (hlen : (x' :: r).length ≤ N + 1)
    {θ : Θ} (hθ : St (x' :: r) = {θ}) (D : Finset ℕ) :
    RtB E N v0 (disclosed (x' :: r) D) ≤ max (E.uState θ) (v0 x') := by
  have hS : (St (x' :: r)).Nonempty := by rw [hθ]; simp
  have := RtB_le_lpVal E N v0 hlen hS D
  rw [naiveBelief_single_of E hθ] at this
  exact this.trans (LP.lpVal_single_le E _ θ)

theorem revRule_opt {x' : Experiment Θ × ℕ} {r : Hist Θ} (hr : r ≠ [])
    (hlen : (x' :: r).length ≤ N + 1) {θ : Θ} (hθ : St (x' :: r) = {θ}) {D : Finset ℕ}
    (hD : revRule E v0 th0 (x' :: r) θ D ≠ 0) (D' : Finset ℕ) :
    RtB E N v0 (disclosed (x' :: r) D') ≤ RtB E N v0 (disclosed (x' :: r) D) := by
  refine (RtB_le_max E N v0 hlen hθ D').trans ?_
  unfold revRule at hD
  split_ifs at hD with hcond
  · obtain rfl := pure_ne hD
    rw [disclosed_all_eq, RtB_revealed E N v0 hr hlen hθ]
    refine max_le le_rfl ?_
    rcases hcond with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  · obtain rfl := pure_ne hD
    rw [disclosed_empty]
    have : RtB E N v0 [x'] = v0 x' := by simp [RtB, vOf]
    rw [this]
    refine max_le ?_ le_rfl
    by_contra hlt
    push Not at hlt
    exact hcond (Or.inl hlt)

theorem desA_opt {x' : Experiment Θ × ℕ} {r : Hist Θ} (hlen : (x' :: r).length ≤ N + 1)
    {θ : Θ} (hθ : θ ∈ St (x' :: r)) {a : Experiment Θ × ℕ} {g : Hist Θ}
    (hd : DesA E N σE v0 (x' :: r) a g) (D' : Finset ℕ) :
    RtB E N v0 (disclosed (x' :: r) D') ≤
      RtB E N v0 (disclosed (x' :: r) (Finset.Icc 1 g.length)) := by
  obtain ⟨h1, hg, hxa, hnr, hgl, hlt⟩ := hd
  have hax : a = x' := by simp only [List.cons.injEq] at h1; exact h1.1.symm
  subst hax
  set θg := thG E (a :: g)
  have hSt : St (a :: r) = {θg} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun θ' h' => ?_⟩
    · have hc : code θ = code θg := by
        rw [h1, ← List.cons_append] at hθ; exact code_of_mem_St hθ
      have : θ = θg := by
        have := congrArg (decode E) hc; rwa [decode_code, decode_code] at this
      rw [← this]; exact hθ
    · have hc : code θ' = code θg := by
        rw [h1, ← List.cons_append] at h'; exact code_of_mem_St h'
      have := congrArg (decode E) hc; rwa [decode_code, decode_code] at this
  refine (RtB_le_max E N v0 hlen hSt D').trans ?_
  rw [h1, disclosed_desig, RtB_partial E N v0 (by simpa using hg) (by simp; omega)]
  exact max_le le_rfl hlt.le

/-- optimality of the disclosure at a full-length chain -/
theorem chain_opt {x' : Experiment Θ × ℕ} {r : Hist Θ} (hlen : (x' :: r).length = N + 1)
    {θ : Θ} (hθ : θ ∈ St (x' :: r)) {s : ℕ} (hc : chainOut (ejAt E Jf) (x' :: r) = some s)
    (hJopt : ∀ g, (St (x' :: g)).Nonempty → Jf (x' :: g) ∈ LP.jointSet E (naiveBelief E (x' :: g)) ∧
      LP.lpObj E (v0 x') (Jf (x' :: g)) = LP.lpVal E (v0 x') (naiveBelief E (x' :: g)))
    (D' : Finset ℕ) :
    RtB E N v0 (disclosed (x' :: r) D') ≤ RtB E N v0 (disclosed (x' :: r)
      (if odecode (A := A) Θ s = none then ∅ else Finset.Icc 1 ((x' :: r).length - 1))) := by
  obtain ⟨h', k, hne, heq⟩ := chainOut_spec hc
  obtain ⟨y, g, rfl⟩ : ∃ y g, h' = y :: g := by
    cases h' with
    | nil => exact absurd rfl hne
    | cons y g => exact ⟨y, g, rfl⟩
  have hy : y = x' := by
    simp only [List.cons_append, List.cons.injEq] at heq; exact heq.1.symm
  subst hy
  have hmem : ∀ z ∈ y :: r, z.1 θ z.2 ≠ 0 := mem_St.1 hθ
  have hθh : θ ∈ St (y :: g) := mem_St.2 fun z hz => hmem z (by
    rw [heq]; exact List.mem_append_left _ (List.mem_append_left _ hz))
  have hej : ejAt E Jf (y :: g) θ s ≠ 0 := hmem (ejAt E Jf (y :: g), s) (by rw [heq]; simp)
  obtain ⟨o, rfl⟩ := ejAt_support E Jf hej
  have hN1 : 1 ≤ N := by
    have := congrArg List.length heq
    simp at this hlen; omega
  have hk : k = N - (y :: g).length := by
    have := congrArg List.length heq
    simp at this hlen ⊢; omega
  have hch : y :: r = chainH E N Jf (y :: g) (ocode Θ o) := by rw [heq, hk]; rfl
  have hS : (St (y :: g)).Nonempty := ⟨θ, hθh⟩
  obtain ⟨hJ, hopt⟩ := hJopt g hS
  have hZ := sum_naiveLik_pos E hS
  have hbθ : 0 < naiveBelief E (y :: g) θ :=
    div_pos (naiveLik_pos E _ θ (mem_St.1 hθh)) hZ
  have hJθ : 0 < Jf (y :: g) θ o := by
    have h1 := hej
    rw [show ejAt E Jf (y :: g) θ (ocode Θ o) = _ from
      ejE_apply_ocode hbθ (hJ.1 θ) (hJ.2.1 θ) o] at h1
    have h2 : 0 < Jf (y :: g) θ o / naiveBelief E (y :: g) θ := by
      by_contra hn; push Not at hn; exact h1 (ENNReal.ofReal_eq_zero.2 hn)
    exact (div_pos_iff_of_pos_right hbθ).1 h2
  have hm : 0 < LP.mass (Jf (y :: g)) o := lt_of_lt_of_le hJθ
    (Finset.single_le_sum (f := fun θ => Jf (y :: g) θ o) (fun θ _ => hJ.1 θ o) (Finset.mem_univ θ))
  have hpost : naiveBelief E (y :: r) = fun θ => Jf (y :: g) θ o / LP.mass (Jf (y :: g)) o := by
    rw [hch]; exact naiveBelief_chainH E N Jf hJ hZ hm
  have hSr : (St (y :: r)).Nonempty := ⟨θ, hθ⟩
  have hb := RtB_le_lpVal E N v0 hlen.le hSr D'
  rw [hpost] at hb
  refine (hb.trans (LP.lpVal_post_le E _ hJ hopt hm)).trans ?_
  cases o with
  | none =>
    rw [odecode_ocode, if_pos rfl, disclosed_empty]
    simp [RtB, vOf, LP.val]
  | some a =>
    rw [odecode_ocode, if_neg (by simp), disclosed_all_eq]
    unfold RtB
    rw [if_neg (by rw [hlen]; omega), if_pos hlen, hpost]
    exact us_le_uBar E (astar_of_obedient E hJ.2.2 hm)

end Bnd

end SelectiveDisclosure


/-! Bounded support: disclosure optimality by designed values at every off-path history. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- **Disclosure optimality (designed values).** -/
theorem dopt_RtB {t : ℕ} {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {r : Hist Θ}
    (hlen : (x' :: r).length ≤ t + 1) (ht : t ≤ N) {θ : Θ} (hθ : θ ∈ St (x' :: r))
    (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
    (hfp1 : ∀ θ, E.uState θ < v0 x' → cc x' θ = 1) (hfp0 : ∀ θ, v0 x' < E.uState θ → cc x' θ = 0)
    (hJopt : ∀ g, (St (x' :: g)).Nonempty → Jf (x' :: g) ∈ LP.jointSet E (naiveBelief E (x' :: g)) ∧
      LP.lpObj E (v0 x') (Jf (x' :: g)) = LP.lpVal E (v0 x') (naiveBelief E (x' :: g)))
    {D : Finset ℕ} (hD : discB E N σE v0 cc Jf th0 t (x' :: r) D ≠ 0) (D' : Finset ℕ) :
    RtB E N v0 (disclosed (x' :: r) D') ≤ RtB E N v0 (disclosed (x' :: r) D) := by
  classical
  rcases eq_or_ne r [] with rfl | hr0
  · rw [disclosed_single', disclosed_single']
  have hlenN : (x' :: r).length ≤ N + 1 := by omega
  unfold discB at hD
  rw [if_neg (not_not.2 (offHead_cons σE hx r))] at hD
  split_ifs at hD with htN hd hfull ho hrv hm hrv2
  · obtain rfl := pure_ne hD
    exact desA_opt E N σE v0 hlenN hθ (Classical.choose_spec (Classical.choose_spec hd)) D'
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hfull.2
    rw [hs, Option.getD_some] at ho
    have hco := chain_opt E N v0 Jf hfull.1 hθ hs hJopt D'
    obtain rfl := pure_ne hD; rwa [if_pos ho] at hco
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hfull.2
    rw [hs, Option.getD_some] at ho
    have hco := chain_opt E N v0 Jf hfull.1 hθ hs hJopt D'
    obtain rfl := pure_ne hD; rwa [if_neg ho] at hco
  · exact revRule_opt E N v0 th0 hr0 hlenN (Classical.choose_spec hrv) hD D'
  · obtain rfl := pure_ne hD
    exact argB_max E N v0 x' r D'
  · -- main path of a revealing type
    have spec := Classical.choose_spec (Classical.choose_spec hm)
    revert spec hD
    generalize Classical.choose (Classical.choose_spec hm) = s
    generalize Classical.choose hm = a
    rintro hD hx2
    have hax : a = x' := by simp only [List.cons.injEq] at hx2; exact hx2.1.symm
    subst hax
    have hcode : ∀ θ', θ' ∈ St (a :: r) → code θ' = s := fun θ' h' => by
      rw [hx2] at h'; exact code_of_mem_St (h := [a]) h'
    have hSt : St (a :: r) = {θ} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hθ, fun θ' h' => ?_⟩
      have := congrArg (decode E) ((hcode θ' h').trans (hcode θ hθ).symm)
      rwa [decode_code, decode_code] at this
    rw [← hcode θ hθ, decode_code] at hD
    refine (RtB_le_max E N v0 hlenN hSt D').trans ?_
    have hRall : RtB E N v0 (a :: r) = E.uState θ := RtB_revealed E N v0 hr0 hlenN hSt
    rcases mixD_support hD with rfl | rfl
    · rw [mixD_empty (hc _).1 (hc _).2] at hD
      have hcpos : 0 < cc a θ := by simpa using hD
      rw [disclosed_empty]
      have : RtB E N v0 [a] = v0 a := by simp [RtB, vOf]
      rw [this]
      refine max_le ?_ le_rfl
      by_contra hlt; push Not at hlt
      rw [hfp0 θ hlt] at hcpos; exact lt_irrefl _ hcpos
    · rw [mixD_one (hc _).1 (hc _).2] at hD
      have hclt : cc a θ < 1 := by simpa using hD
      rw [hx2, disclosed_two', if_pos (Finset.mem_singleton_self 1), ← hx2, hRall]
      refine max_le le_rfl ?_
      by_contra hlt; push Not at hlt
      rw [hfp1 θ hlt] at hclt; exact lt_irrefl _ hclt
  · exact revRule_opt E N v0 th0 hr0 hlenN (Classical.choose_spec hrv2) hD D'
  · obtain rfl := pure_ne hD
    exact argB_max E N v0 x' r D'

end Bnd

end SelectiveDisclosure


/-! Bounded support: the hypotheses of the construction and disclosure optimality. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (N : ℕ) (σE : Experiment Θ)
  (lx : Experiment Θ × ℕ → PMF A) (cc : Experiment Θ × ℕ → Θ → ℝ)
  (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- the hypotheses on the data of the bounded-support construction -/
structure HypB : Prop where
  hA1 : E.Assumption1
  hpN : p N ≠ 0
  hmax : ∀ t, N < t → p t = 0
  hc : ∀ x' θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1
  hfp1 : ∀ x' θ, x'.1 ≠ σE → E.uState θ < v0L E lx x' → cc x' θ = 1
  hfp0 : ∀ x' θ, x'.1 ≠ σE → v0L E lx x' < E.uState θ → cc x' θ = 0
  hJopt : ∀ x' : Experiment Θ × ℕ, x'.1 ≠ σE → ∀ g, (St (x' :: g)).Nonempty →
    Jf (x' :: g) ∈ LP.jointSet E (naiveBelief E (x' :: g)) ∧
      LP.lpObj E (v0L E lx x') (Jf (x' :: g)) = LP.lpVal E (v0L E lx x') (naiveBelief E (x' :: g))
  hSC : ∀ x : Experiment Θ × ℕ, x.1 = σE → (St [x]).Nonempty →
    E.StronglyCredible (naiveBelief E [x])
  hv0rev : ∀ x' θ, x'.1 ≠ σE → St [x'] = {θ} → v0L E lx x' = E.uState θ

variable {E p N σE lx cc Jf th0}

theorem RB_on_le {x : Experiment Θ × ℕ} (hx : x.1 = σE) {g : Hist Θ} (hg : g ≠ [])
    (hne : (recvInfo p (x :: g)).Nonempty) (hSC : E.StronglyCredible (naiveBelief E [x])) :
    recvValue E (αB E p N σE lx cc Jf th0) (x :: g) ≤ E.uBar (naiveBelief E [x]) := by
  have hα : αB E p N σE lx cc Jf th0 (x :: g) =
      PMF.pure (worstU E (recvBelief (νB E p N σE lx cc Jf th0) p (x :: g))) := by
    simp only [αB, alphaB, if_pos hx, if_neg hg]
  rw [recvValue_pure E _ _ _ hα, us_worstU]
  obtain ⟨hμ, hμS⟩ := suppIn_recvB E p N σE lx cc Jf th0 hne
  refine hSC _ hμ fun θ hθ => naiveBelief_pos E ?_
  exact St_mono (fun y hy => by simp at hy; simp [hy]) (hμS θ hθ.ne')

theorem disc_onB {t : ℕ} {x : Experiment Θ × ℕ} (hx : x.1 = σE) (r : Hist Θ) {D : Finset ℕ}
    (hD : (GB E N σE lx cc Jf th0).disclose t (x :: r) D ≠ 0) : D = ∅ := by
  rw [(sigB_onHead E N σE (v0L E lx) cc Jf th0).disc t x r hx] at hD; exact pure_ne hD

/-- **Disclosure optimality** at every feasible disclosure node. -/
theorem dopt_allB (H : HypB E p N σE lx cc Jf) {t : ℕ} {hs : Hist Θ} (hne : hs ≠ [])
    (hpt : p t ≠ 0) (hlen : hs.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St hs) {D : Finset ℕ}
    (hD : (GB E N σE lx cc Jf th0).disclose t hs D ≠ 0) (D' : Finset ℕ) :
    recvValue E (αB E p N σE lx cc Jf th0) (disclosed hs D') ≤
      recvValue E (αB E p N σE lx cc Jf th0) (disclosed hs D) := by
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => exact absurd rfl hne
    | cons y r => exact ⟨y, r, rfl⟩
  have hrecv := fun D => recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθ D
  have ht : t ≤ N := by by_contra h; exact hpt (H.hmax t (by omega))
  by_cases hy : y.1 = σE
  · obtain rfl := disc_onB hy r hD
    rw [disclosed_empty, RB_on_head E p N σE lx cc Jf th0 hy (by
      have := hrecv ∅; rwa [disclosed_empty] at this)]
    have hSx : (St [y]).Nonempty :=
      ⟨θ, St_mono (fun z hz => by simp at hz; simp [hz]) hθ⟩
    obtain ⟨g, hg⟩ := disclosed_cons y r D'
    have hne' := hrecv D'
    rw [hg] at hne' ⊢
    rcases eq_or_ne g [] with rfl | hg0
    · exact (RB_on_head E p N σE lx cc Jf th0 hy hne').le
    · exact RB_on_le hy hg0 hne' (H.hSC y hy hSx)
  · obtain ⟨g, hg⟩ := disclosed_cons y r D'
    obtain ⟨g', hg'⟩ := disclosed_cons y r D
    have h1 := hrecv D'
    have h2 := hrecv D
    rw [hg] at h1 ⊢
    rw [hg'] at h2 ⊢
    rw [RB_off E p N σE lx cc Jf th0 H.hA1 H.hpN H.hmax hy h1,
      RB_off E p N σE lx cc Jf th0 H.hA1 H.hpN H.hmax hy h2, ← hg, ← hg']
    exact dopt_RtB E N σE (v0L E lx) cc Jf th0 hy hlen ht hθ (H.hc y) (fun θ => H.hfp1 y θ hy)
      (fun θ => H.hfp0 y θ hy) (H.hJopt y hy) hD D'

theorem expect_disc_optB (H : HypB E p N σE lx cc Jf) {t : ℕ} {hs : Hist Θ} (hne : hs ≠ [])
    (hpt : p t ≠ 0) (hlen : hs.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St hs)
    (σs' : SenderStrategy Θ) :
    expect (σs'.contDisc t hs) (recvValue E (αB E p N σE lx cc Jf th0)) ≤
      expect ((GB E N σE lx cc Jf th0).contDisc t hs) (recvValue E (αB E p N σE lx cc Jf th0)) := by
  have h := disc_optimal E (αB E p N σE lx cc Jf th0) (GB E N σE lx cc Jf th0) σs' t hs
    (Pi.single θ 1) (fun θ' => by by_cases h : θ' = θ <;> simp [h])
    (fun D hD D' => dopt_allB H hne hpt hlen hθ hD D')
  simpa [contValueDisc, Pi.single_apply] using h

/-- the disclosure condition of `IsPEBE` -/
theorem disc_condB (H : HypB E p N σE lx cc Jf) {ν : ConditionalLaw (Play Θ)} (hcps : IsCPS p ν)
    (t : ℕ) (hs : Hist Θ) (hS : (senderDiscInfo p t hs).Nonempty)
    (σs' : SenderStrategy Θ) :
    contValueDisc E σs' (αB E p N σE lx cc Jf th0) t hs (senderDiscBelief ν p t hs) ≤
      contValueDisc E (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) t hs
        (senderDiscBelief ν p t hs) := by
  unfold contValueDisc
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hb : senderDiscBelief ν p t hs θ = 0
  · simp [hb]
  obtain ⟨hpt, hne, hl, hθ⟩ := disc_of_belief hcps hS hb
  exact mul_le_mul_of_nonneg_left (expect_disc_optB H hne hpt hl hθ σs') ENNReal.toReal_nonneg

end Bnd

end SelectiveDisclosure


/-! Bounded support: sequential rationality state by state for the revealing types and on path. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]

section Gen

variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- below full length, designed values are at most `max(u(θ), v₀)` for every consistent `θ` -/
theorem RtB_le_max_rev {x' : Experiment Θ × ℕ} {r : Hist Θ} (hlen : (x' :: r).length ≤ N)
    {θ : Θ} (hθ : θ ∈ St (x' :: r)) (D : Finset ℕ) :
    RtB E N v0 (disclosed (x' :: r) D) ≤ max (E.uState θ) (v0 x') := by
  obtain ⟨g, hg⟩ := disclosed_cons x' r D
  have hdl := disclosed_length_le (x' :: r) D
  have hθR : θ ∈ St (disclosed (x' :: r) D) := St_disclosed _ D hθ
  rw [hg] at hdl hθR ⊢
  rcases eq_or_ne g [] with rfl | hg0
  · have : RtB E N v0 [x'] = v0 x' := by simp [RtB, vOf]
    rw [this]; exact le_max_right _ _
  · rw [RtB_partial E N v0 (by simpa using hg0) (by omega)]
    exact (thG_le E ⟨θ, hθR⟩ hθR).trans (le_max_left _ _)

/-- the value of the prescribed disclosure at a revealed off-path history -/
theorem RtB_val_revealed {t : ℕ} {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {r : Hist Θ}
    (hlen : (x' :: r).length ≤ t + 1) (ht : t ≤ N) {θ : Θ} (hθ : St (x' :: r) = {θ})
    (hc : ∀ θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
    (hfp1 : ∀ θ, E.uState θ < v0 x' → cc x' θ = 1) (hfp0 : ∀ θ, v0 x' < E.uState θ → cc x' θ = 0)
    (hJopt : ∀ g, (St (x' :: g)).Nonempty → Jf (x' :: g) ∈ LP.jointSet E (naiveBelief E (x' :: g)) ∧
      LP.lpObj E (v0 x') (Jf (x' :: g)) = LP.lpVal E (v0 x') (naiveBelief E (x' :: g)))
    (hv0 : r = [] → v0 x' = E.uState θ)
    {D : Finset ℕ} (hD : discB E N σE v0 cc Jf th0 t (x' :: r) D ≠ 0) :
    RtB E N v0 (disclosed (x' :: r) D) = max (E.uState θ) (v0 x') := by
  have hθm : θ ∈ St (x' :: r) := by rw [hθ]; simp
  have hlenN : (x' :: r).length ≤ N + 1 := by omega
  refine le_antisymm (RtB_le_max E N v0 hlenN hθ D) ?_
  have hopt := fun D' => dopt_RtB E N σE v0 cc Jf th0 hx hlen ht hθm hc hfp1 hfp0 hJopt hD D'
  rcases eq_or_ne r [] with rfl | hr0
  · have h1 : RtB E N v0 [x'] = v0 x' := by simp [RtB, vOf]
    rw [disclosed_single', h1, hv0 rfl, max_self]
  refine max_le ?_ ?_
  · have := hopt (Finset.Icc 1 ((x' :: r).length - 1))
    rwa [disclosed_all_eq, RtB_revealed E N v0 hr0 hlenN hθ] at this
  · have := hopt ∅
    rw [disclosed_empty] at this
    have h1 : RtB E N v0 [x'] = v0 x' := by simp [RtB, vOf]
    rwa [h1] at this

end Gen

end Bnd

end SelectiveDisclosure


/-! Bounded support: sequential rationality state by state (revealing types, on path, and at
full-length nodes). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σE : Experiment Θ}
  {lx : Experiment Θ × ℕ → PMF A} {cc : Experiment Θ × ℕ → Θ → ℝ}
  {Jf : Hist Θ → Θ → Option A → ℝ} {th0 : Experiment Θ × ℕ → Θ}

theorem dopt_onB (H : HypB E p N σE lx cc Jf) {t : ℕ} {x : Experiment Θ × ℕ} {r : Hist Θ}
    (hx : x.1 = σE) (hpt : p t ≠ 0) (hlen : (x :: r).length ≤ t + 1) {θ : Θ}
    (hθ : θ ∈ St (x :: r)) (D' : Finset ℕ) :
    recvValue E (αB E p N σE lx cc Jf th0) (disclosed (x :: r) D') ≤ E.uBar (naiveBelief E [x]) := by
  have hrecv := fun D => recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθ D
  have hSx : (St [x]).Nonempty := ⟨θ, St_mono (fun z hz => by simp at hz; simp [hz]) hθ⟩
  obtain ⟨g, hg⟩ := disclosed_cons x r D'
  have hne' := hrecv D'
  rw [hg] at hne' ⊢
  rcases eq_or_ne g [] with rfl | hg0
  · exact (RB_on_head E p N σE lx cc Jf th0 hx hne').le
  · exact RB_on_le hx hg0 hne' (H.hSC x hx hSx)

theorem reach_revealedB {θ : Θ} {t : ℕ} (ht : t ≠ N) {h : Hist Θ} (hθ : θ ∈ St h) (n : ℕ)
    (hn : 1 ≤ n) {hs : Hist Θ} (hreach : (GB E N σE lx cc Jf th0).addRun θ t n h hs ≠ 0)
    (hoff : OffHead σE h) : Revealed hs := by
  by_cases hr : Revealed h
  · rw [addRun_of_stop _ θ t (nextB_t_rev E N σE Jf ht hoff hr)] at hreach
    obtain rfl := pure_ne hreach; exact hr
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hrev : Revealed (h ++ [(revE, code θ)]) := by
      refine revealed_of_revE ⟨θ, mem_St.2 fun y hy => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact mem_St.1 hθ y hy
      · simp [revE, PMF.pure_apply]
    rw [addRun_step _ θ t m (nextB_t_nr E N σE Jf ht hoff hr)] at hreach
    have hrv : revE θ = PMF.pure (code θ) := rfl
    rw [hrv, PMF.pure_bind, addRun_of_stop _ θ t (nextB_t_rev E N σE Jf ht
      (offHead_append σE hoff _) hrev)] at hreach
    obtain rfl := pure_ne hreach; exact hrev

/-- **Sequential rationality state by state** (all nodes except type `N`'s off-path nodes with
budget left). -/
theorem eopt_thetaB (H : HypB E p N σE lx cc Jf) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hpt : p t ≠ 0) (hlen : h.length ≤ t + 1) (hθ : θ ∈ St h)
    (hcase : h.length = t + 1 ∨ t ≠ N ∨ ¬ OffHead σE h) (σs' : SenderStrategy Θ) :
    expect (σs'.contExp θ t h) (recvValue E (αB E p N σE lx cc Jf th0)) ≤
      expect ((GB E N σE lx cc Jf th0).contExp θ t h) (recvValue E (αB E p N σE lx cc Jf th0)) := by
  have htN : t ≤ N := by by_contra hc; exact hpt (H.hmax t (by omega))
  rcases (Nat.lt_or_ge h.length (t + 1)) with hlt | hge
  swap
  · have hl : h.length = t + 1 := le_antisymm hlen hge
    rw [contExp_full _ θ hl, contExp_full _ θ hl]
    exact expect_disc_optB H hne hpt hlen hθ σs'
  obtain ⟨x, r, rfl⟩ : ∃ x r, h = x :: r := by
    cases h with
    | nil => exact absurd rfl hne
    | cons x r => exact ⟨x, r, rfl⟩
  have hpos : ∀ y ∈ x :: r, y.1 θ y.2 ≠ 0 := mem_St.1 hθ
  by_cases hx : x.1 = σE
  · have hSx : (recvInfo p [x]).Nonempty := by
      have := recv_nonempty_of p hpt (List.cons_ne_nil _ _) hlen hθ ∅
      rwa [disclosed_empty] at this
    refine (expect_contExp_le E _ σs' θ t _ hlen hpos (E.uBar (naiveBelief E [x])) ?_).trans
      (le_expect_of_support _ (bdd_recvValue E _) fun h' hh => ?_)
    · intro hs D hpre hl hp
      obtain ⟨zs, rfl⟩ := hpre
      exact dopt_onB H hx hpt hl (mem_St.2 hp) D
    · obtain ⟨hs, D, ⟨zs, rfl⟩, -, -, -, hD, rfl⟩ := contExp_support _ θ t _ hh
      rw [List.cons_append] at hD ⊢
      obtain rfl := disc_onB hx _ hD
      rw [disclosed_empty, RB_on_head E p N σE lx cc Jf th0 hx hSx]
  · have htN' : t ≠ N := by
      rcases hcase with h1 | h1 | h1
      · omega
      · exact h1
      · exact absurd (offHead_cons σE hx r) h1
    have htN1 : t + 1 ≤ N := by omega
    refine (expect_contExp_le E _ σs' θ t _ hlen hpos (max (E.uState θ) (v0L E lx x)) ?_).trans
      (le_expect_of_support _ (bdd_recvValue E _) fun h' hh => ?_)
    · intro hs D hpre hl hp
      obtain ⟨zs, rfl⟩ := hpre
      rw [List.cons_append] at hl hp ⊢
      have hne' := recv_nonempty_of p hpt (List.cons_ne_nil _ _) hl (mem_St.2 hp) D
      obtain ⟨g, hg⟩ := disclosed_cons x (r ++ zs) D
      rw [hg] at hne' ⊢
      rw [RB_off E p N σE lx cc Jf th0 H.hA1 H.hpN H.hmax hx hne', ← hg]
      exact RtB_le_max_rev E N (v0L E lx) (by omega) (mem_St.2 hp) D
    · obtain ⟨hs, D, hpre, hl, hp, hrun, hD, rfl⟩ := contExp_support _ θ t _ hh
      have hrev := reach_revealedB htN' hθ _ (by omega) hrun (offHead_cons σE hx r)
      obtain ⟨zs, rfl⟩ := hpre
      rw [List.cons_append] at hD hrev hp ⊢
      obtain ⟨θ', hθ'⟩ := hrev
      have hθm : θ ∈ St (x :: (r ++ zs)) := mem_St.2 (hp hpos)
      have : θ = θ' := by rw [hθ'] at hθm; simpa using hθm
      subst this
      have hl' : (x :: (r ++ zs)).length ≤ t + 1 := by
        simp only [List.length_cons, List.length_append] at hl hlt ⊢; omega
      have hne' := recv_nonempty_of p hpt (List.cons_ne_nil _ _) hl' hθm D
      obtain ⟨g, hg⟩ := disclosed_cons x (r ++ zs) D
      rw [hg] at hne' ⊢
      rw [RB_off E p N σE lx cc Jf th0 H.hA1 H.hpN H.hmax hx hne', ← hg]
      rw [RtB_val_revealed E N σE (v0L E lx) cc Jf th0 hx hl' htN hθ' (H.hc x)
        (fun θ => H.hfp1 x θ hx) (fun θ => H.hfp0 x θ hx) (H.hJopt x hx)
        (fun hr0 => H.hv0rev x θ hx (by rw [← hr0]; simpa using hθ')) hD]

end Bnd

end SelectiveDisclosure


/-! Bounded support: type `N`'s equilibrium value at off-path nodes is at least the recommendation
value. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)

/-- at a full-length chain the prescribed disclosure is worth at least the recommendation value -/
theorem chain_ge {x' : Experiment Θ × ℕ} {r : Hist Θ} (hlen : (x' :: r).length = N + 1)
    {θ : Θ} (hθ : θ ∈ St (x' :: r)) {s : ℕ} (hc : chainOut (ejAt E Jf) (x' :: r) = some s)
    (hJopt : ∀ g, (St (x' :: g)).Nonempty → Jf (x' :: g) ∈ LP.jointSet E (naiveBelief E (x' :: g)) ∧
      LP.lpObj E (v0 x') (Jf (x' :: g)) = LP.lpVal E (v0 x') (naiveBelief E (x' :: g)))
    :
    LP.lpVal E (v0 x') (naiveBelief E (x' :: r)) ≤ RtB E N v0 (disclosed (x' :: r)
      (if odecode (A := A) Θ s = none then ∅ else Finset.Icc 1 ((x' :: r).length - 1))) := by
  obtain ⟨h', k, hne, heq⟩ := chainOut_spec hc
  obtain ⟨y, g, rfl⟩ : ∃ y g, h' = y :: g := by
    cases h' with
    | nil => exact absurd rfl hne
    | cons y g => exact ⟨y, g, rfl⟩
  have hy : y = x' := by
    simp only [List.cons_append, List.cons.injEq] at heq; exact heq.1.symm
  subst hy
  have hmem : ∀ z ∈ y :: r, z.1 θ z.2 ≠ 0 := mem_St.1 hθ
  have hθh : θ ∈ St (y :: g) := mem_St.2 fun z hz => hmem z (by
    rw [heq]; exact List.mem_append_left _ (List.mem_append_left _ hz))
  have hej : ejAt E Jf (y :: g) θ s ≠ 0 := hmem (ejAt E Jf (y :: g), s) (by rw [heq]; simp)
  obtain ⟨o, rfl⟩ := ejAt_support E Jf hej
  have hN1 : 1 ≤ N := by
    have := congrArg List.length heq
    simp at this hlen; omega
  have hk : k = N - (y :: g).length := by
    have := congrArg List.length heq
    simp at this hlen ⊢; omega
  have hch : y :: r = chainH E N Jf (y :: g) (ocode Θ o) := by rw [heq, hk]; rfl
  have hS : (St (y :: g)).Nonempty := ⟨θ, hθh⟩
  obtain ⟨hJ, hopt⟩ := hJopt g hS
  have hZ := sum_naiveLik_pos E hS
  have hbθ : 0 < naiveBelief E (y :: g) θ :=
    div_pos (naiveLik_pos E _ θ (mem_St.1 hθh)) hZ
  have hJθ : 0 < Jf (y :: g) θ o := by
    have h1 := hej
    rw [show ejAt E Jf (y :: g) θ (ocode Θ o) = _ from
      ejE_apply_ocode hbθ (hJ.1 θ) (hJ.2.1 θ) o] at h1
    have h2 : 0 < Jf (y :: g) θ o / naiveBelief E (y :: g) θ := by
      by_contra hn; push Not at hn; exact h1 (ENNReal.ofReal_eq_zero.2 hn)
    exact (div_pos_iff_of_pos_right hbθ).1 h2
  have hm : 0 < LP.mass (Jf (y :: g)) o := lt_of_lt_of_le hJθ
    (Finset.single_le_sum (f := fun θ => Jf (y :: g) θ o) (fun θ _ => hJ.1 θ o) (Finset.mem_univ θ))
  have hpost : naiveBelief E (y :: r) = fun θ => Jf (y :: g) θ o / LP.mass (Jf (y :: g)) o := by
    rw [hch]; exact naiveBelief_chainH E N Jf hJ hZ hm
  have hSr : (St (y :: r)).Nonempty := ⟨θ, hθ⟩
  rw [hpost]
  refine (LP.lpVal_post_le E _ hJ hopt hm).trans ?_
  cases o with
  | none =>
    rw [odecode_ocode, if_pos rfl, disclosed_empty]
    simp [RtB, vOf, LP.val]
  | some a =>
    rw [odecode_ocode, if_neg (by simp), disclosed_all_eq]
    unfold RtB
    rw [if_neg (by rw [hlen]; omega), if_pos hlen, hpost]
    exact us_le_uBar E (astar_of_obedient E hJ.2.2 hm)

end Bnd

end SelectiveDisclosure


/-! Off-path beliefs after a deviation in the initial experiment: type 0 pins them. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- A receiver information set reached with positive probability starts with an initial pair
whose experiment is chosen with positive probability. -/
theorem recvLaw_head (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) {hr : Hist Θ}
    (h : σs.recvLaw θ t hr ≠ 0) :
    ∃ σ0 s0 rest, σs.init σ0 ≠ 0 ∧ hr = (σ0, s0) :: rest := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc at h
  rw [← PMF.mem_support_iff] at h
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨σ0, hσ0, s0, hs0, hs, hhs, D, -, rfl⟩ := h
  rw [PMF.mem_support_iff] at hσ0 hhs
  obtain ⟨⟨rest, rfl⟩, -, -⟩ := addRun_support σs θ t _ _ _ hhs
  exact ⟨σ0, s0, ((rest.zipIdx 1).filter (fun y => y.2 ∈ D)).map Prod.fst, hσ0, rfl⟩

theorem recvLaw_head' (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) {hr : Hist Θ}
    (h : σs.recvLaw θ t hr ≠ 0) :
    ∃ σ0 s0 rest, σs.init σ0 ≠ 0 ∧ σ0 θ s0 ≠ 0 ∧ hr = (σ0, s0) :: rest := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc at h
  rw [← PMF.mem_support_iff] at h
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨σ0, hσ0, s0, hs0, hs, hhs, D, -, rfl⟩ := h
  rw [PMF.mem_support_iff] at hσ0 hhs hs0
  obtain ⟨⟨rest, rfl⟩, -, -⟩ := addRun_support σs θ t _ _ _ hhs
  exact ⟨σ0, s0, ((rest.zipIdx 1).filter (fun y => y.2 ∈ D)).map Prod.fst, hσ0, hs0, rfl⟩

/-- Plays whose full history begins with the initial pair `x`. -/
def initClass (p : PMF ℕ) (x : Experiment Θ × ℕ) : Set (Play Θ) :=
  {P | Feasible p P ∧ [x] <+: P.hs}

theorem recvInfo_sub_initClass (p : PMF ℕ) (x : Experiment Θ × ℕ) :
    recvInfo p [x] ⊆ initClass p x := by
  intro P hP
  refine ⟨hP.1, ?_⟩
  obtain ⟨hf, hd⟩ := hP
  cases hhs : P.hs with
  | nil => exact absurd hhs hf.2.1
  | cons y rest =>
    rw [hhs] at hd
    simp only [disclosed, List.cons.injEq] at hd
    rw [hd.1]; exact ⟨rest, rfl⟩

theorem node_sub_initClass (p : PMF ℕ) (x : Experiment Θ × ℕ) (θ : Θ) (t : ℕ) :
    nodeSet p θ t [x] ⊆ initClass p x := fun P hP => ⟨hP.1, hP.2.2.2⟩

/-- The node of type `0` after the initial pair is a set of plays of the information set `[x]`. -/
theorem node0_sub_recvInfo (p : PMF ℕ) (x : Experiment Θ × ℕ) (θ : Θ) :
    nodeSet p θ 0 [x] ⊆ recvInfo p [x] ∩ {P | P.θ = θ} := by
  intro P hP
  obtain ⟨hf, hθ, ht, hpre⟩ := hP
  refine ⟨⟨hf, ?_⟩, hθ⟩
  have hlen : P.hs.length ≤ 1 := by have := hf.2.2.1; rw [ht] at this; simpa using this
  have heq : [x] = P.hs := hpre.eq_of_length (le_antisymm (by simpa using hpre.length_le) hlen)
  rw [← heq]; simp [disclosed]

theorem initClass_sub (p : PMF ℕ) (x : Experiment Θ × ℕ) : initClass p x ⊆ feasibleSet p :=
  fun P hP => hP.1

theorem initClass_cover (p : PMF ℕ) (x : Experiment Θ × ℕ) :
    initClass p x ⊆ ⋃ i : ℕ × Θ, nodeSet p i.2 i.1 [x] := by
  intro P hP
  exact Set.mem_iUnion.2 ⟨(P.t, P.θ), hP.1, rfl, rfl, hP.2⟩

/-- After any initial pair `(σ₀, s₀)`, the type-0 node in a state `θ` with `σ₀(s₀|θ) > 0` has
positive conditional probability given the class of plays that begin with `(σ₀, s₀)`. -/
theorem node0_pos {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (θ : Θ) (hp0 : p 0 ≠ 0) (hq : σ₀ θ s₀ ≠ 0) :
    ν (initClass p (σ₀, s₀)) (nodeSet p θ 0 [(σ₀, s₀)]) ≠ 0 := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  -- the type-0 play in state θ
  set P0 : Play Θ := ⟨θ, 0, [x], ∅⟩
  have hP0 : Feasible p P0 := by
    refine ⟨hp0, by simp [P0], by simp [P0], ?_, by simp [P0]⟩
    intro y hy; simp [P0] at hy; subst hy; exact hq
  have hP0node : P0 ∈ nodeSet p θ 0 [x] := ⟨hP0, rfl, rfl, List.prefix_refl _⟩
  have hΨne : Ψ.Nonempty := ⟨P0, node_sub_initClass p x θ 0 hP0node⟩
  -- some node of the class has positive conditional probability
  obtain ⟨⟨t1, θ1⟩, hpos1⟩ : ∃ i : ℕ × Θ, ν Ψ (nodeSet p i.2 i.1 [x]) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h1 : ν Ψ Ψ = 1 := hν.supported Ψ hΨF hΨne
    have h2 : cpsM hν Ψ hΨF hΨne (⋃ i : ℕ × Θ, nodeSet p i.2 i.1 [x]) = 0 := by
      rw [measure_iUnion_null_iff]
      intro i; rw [cpsM_apply]; exact hall i
    have h3 := measure_mono_null (initClass_cover p x) h2
    rw [cpsM_apply, h1] at h3
    exact one_ne_zero h3
  set X := nodeSet p θ 0 ([] : Hist Θ)
  set Y := nodeSet p θ1 t1 ([] : Hist Θ)
  set X' := nodeSet p θ 0 [x]
  set Y' := nodeSet p θ1 t1 [x]
  have hY'ne : Y'.Nonempty := by
    rcases Set.eq_empty_or_nonempty Y' with hc | hc
    · rw [hc] at hpos1; exact absurd (hν.empty Ψ hΨF hΨne) hpos1
    · exact hc
  obtain ⟨Q, hQ⟩ := hY'ne
  have hpt1 : p t1 ≠ 0 := by have := hQ.1.1; rw [hQ.2.2.1] at this; exact this
  have hXF : X ∪ Y ⊆ feasibleSet p := Set.union_subset (fun P hP => hP.1) (fun P hP => hP.1)
  have hXne : (X ∪ Y).Nonempty := ⟨P0, Or.inl ⟨hP0, rfl, rfl, List.nil_prefix⟩⟩
  have hXpos : ν (X ∪ Y) X ≠ 0 := by
    have hc := hν.chain X (X ∪ Y) (feasibleSet p) Set.subset_union_left hXF le_rfl hXne
    have hr : ν (feasibleSet p) X ≠ 0 := by
      rw [hind.root]; exact mul_ne_zero (E.prior_pos θ) hp0
    intro h0; rw [h0, zero_mul] at hc; exact hr hc.symm
  have hYpos : ν (X ∪ Y) Y ≠ 0 := by
    have hc := hν.chain Y (X ∪ Y) (feasibleSet p) Set.subset_union_right hXF le_rfl hXne
    have hr : ν (feasibleSet p) Y ≠ 0 := by
      rw [hind.root]; exact mul_ne_zero (E.prior_pos θ1) hpt1
    intro h0; rw [h0, zero_mul] at hc; exact hr hc.symm
  have hX'Ψ : X' ∪ Y' ⊆ Ψ :=
    Set.union_subset (node_sub_initClass p x θ 0) (node_sub_initClass p x θ1 t1)
  have hX'ne : (X' ∪ Y').Nonempty := ⟨Q, Or.inr hQ⟩
  have hY'pos : ν (X' ∪ Y') Y' ≠ 0 := by
    have hc := hν.chain Y' (X' ∪ Y') Ψ Set.subset_union_right hX'Ψ hΨF hX'ne
    intro h0; rw [h0, zero_mul] at hc; exact hpos1 hc.symm
  have hodds := hind.odds_init θ θ1 0 t1 σ₀ s₀
  unfold OddsCond at hodds
  have hX'pos : ν (X' ∪ Y') X' ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hodds
    exact (mul_ne_zero (mul_ne_zero hY'pos hq) hXpos) hodds.symm
  have hΨX' : ν Ψ X' ≠ 0 := by
    have hc := hν.chain X' (X' ∪ Y') Ψ Set.subset_union_left hX'Ψ hΨF hX'ne
    have hU : ν Ψ (X' ∪ Y') ≠ 0 := by
      intro h0
      exact hpos1 (le_antisymm (h0 ▸ cps_mono hν hΨF hΨne Set.subset_union_right) (zero_le))
    rw [← hc]; exact mul_ne_zero hX'pos hU
  exact hΨX'

/-- **Type 0 pins the belief after an initial pair.** If type `0` has positive probability and
the outcome `s₀` of `σ₀` has positive probability in state `θ`, then in every induced CPS the
receiver's belief at the information set `[(σ₀, s₀)]` gives `θ` positive probability, even when
`σ₀` is never chosen. -/
theorem recvBelief_init_pos {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (θ : Θ) (hp0 : p 0 ≠ 0) (hq : σ₀ θ s₀ ≠ 0) :
    0 < recvBelief ν p [(σ₀, s₀)] θ := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  set P0 : Play Θ := ⟨θ, 0, [x], ∅⟩
  have hP0 : Feasible p P0 := by
    refine ⟨hp0, by simp [P0], by simp [P0], ?_, by simp [P0]⟩
    intro y hy; simp [P0] at hy; subst hy; exact hq
  have hP0node : P0 ∈ nodeSet p θ 0 [x] := ⟨hP0, rfl, rfl, List.prefix_refl _⟩
  have hΨne : Ψ.Nonempty := ⟨P0, node_sub_initClass p x θ 0 hP0node⟩
  have hΨX' : ν Ψ (nodeSet p θ 0 [x]) ≠ 0 := node0_pos hν hind σ₀ s₀ θ hp0 hq
  -- pass to the information set
  set R := recvInfo p [x]
  have hRΨ : R ⊆ Ψ := recvInfo_sub_initClass p x
  have hRne : R.Nonempty := ⟨P0, (node0_sub_recvInfo p x θ hP0node).1⟩
  have hC : ν Ψ (R ∩ {P | P.θ = θ}) ≠ 0 := by
    intro h0
    exact hΨX' (le_antisymm (h0 ▸ cps_mono hν hΨF hΨne (node0_sub_recvInfo p x θ)) (zero_le))
  have hRF : R ⊆ feasibleSet p := hRΨ.trans hΨF
  have hRC : ν R (R ∩ {P | P.θ = θ}) ≠ 0 := by
    have hc := hν.chain (R ∩ {P | P.θ = θ}) R Ψ Set.inter_subset_left hRΨ hΨF hRne
    intro h0; rw [h0, zero_mul] at hc; exact hC hc.symm
  have hge : ν R (R ∩ {P | P.θ = θ}) ≤ ν R {P | P.θ = θ} :=
    cps_mono hν hRF hRne Set.inter_subset_right
  unfold recvBelief
  exact ENNReal.toReal_pos (fun h0 => hRC (le_antisymm (h0 ▸ hge) (zero_le)))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hRF hRne _))

end Infra

end SelectiveDisclosure


/-! Two-sided bounds on the receiver's belief after an initial pair, from type 0. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem node_sub_root (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeSet p θ t h ⊆ nodeSet p θ t [] :=
  fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1, List.nil_prefix⟩

/-- Cross-multiplied odds between two nodes after the initial pair, relative to the class of plays
beginning with it. -/
theorem init_cross {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (hΨne : (initClass p (σ₀, s₀)).Nonempty)
    (θ θ' : Θ) (t t' : ℕ) :
    ν (initClass p (σ₀, s₀)) (nodeSet p θ t [(σ₀, s₀)]) *
        (σ₀ θ' s₀ * ν (feasibleSet p) (nodeSet p θ' t' [])) =
      ν (initClass p (σ₀, s₀)) (nodeSet p θ' t' [(σ₀, s₀)]) *
        (σ₀ θ s₀ * ν (feasibleSet p) (nodeSet p θ t [])) := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  set X := nodeSet p θ t ([] : Hist Θ)
  set Y := nodeSet p θ' t' ([] : Hist Θ)
  set X' := nodeSet p θ t [x]
  set Y' := nodeSet p θ' t' [x]
  have hXX : X' ⊆ X := node_sub_root p θ t [x]
  have hYY : Y' ⊆ Y := node_sub_root p θ' t' [x]
  have hU : X' ∪ Y' ⊆ Ψ :=
    Set.union_subset (node_sub_initClass p x θ t) (node_sub_initClass p x θ' t')
  rcases Set.eq_empty_or_nonempty (X' ∪ Y') with hUe | hUne
  · have h1 : X' = ∅ := Set.subset_eq_empty Set.subset_union_left hUe
    have h2 : Y' = ∅ := Set.subset_eq_empty Set.subset_union_right hUe
    rw [h1, h2, hν.empty Ψ hΨF hΨne, zero_mul, zero_mul]
  · have hV : (X ∪ Y).Nonempty := hUne.mono (Set.union_subset_union hXX hYY)
    have hVF : X ∪ Y ⊆ feasibleSet p := Set.union_subset (fun P hP => hP.1) (fun P hP => hP.1)
    have c1 := hν.chain X' (X' ∪ Y') Ψ Set.subset_union_left hU hΨF hUne
    have c2 := hν.chain Y' (X' ∪ Y') Ψ Set.subset_union_right hU hΨF hUne
    have c3 := hν.chain X (X ∪ Y) (feasibleSet p) Set.subset_union_left hVF le_rfl hV
    have c4 := hν.chain Y (X ∪ Y) (feasibleSet p) Set.subset_union_right hVF le_rfl hV
    have hodds := hind.odds_init θ θ' t t' σ₀ s₀
    unfold OddsCond at hodds
    rw [← c1, ← c2, ← c3, ← c4]
    calc ν (X' ∪ Y') X' * ν Ψ (X' ∪ Y') * (σ₀ θ' s₀ * (ν (X ∪ Y) Y * ν (feasibleSet p) (X ∪ Y)))
        = (ν (X' ∪ Y') X' * σ₀ θ' s₀ * ν (X ∪ Y) Y) * (ν Ψ (X' ∪ Y') * ν (feasibleSet p) (X ∪ Y)) := by
          ring
      _ = (ν (X' ∪ Y') Y' * σ₀ θ s₀ * ν (X ∪ Y) X) * (ν Ψ (X' ∪ Y') * ν (feasibleSet p) (X ∪ Y)) := by
          rw [hodds]
      _ = _ := by ring

/-- **Belief bounds after an initial pair.** At the information set `[(σ₀, s₀)]`, type 0 forces
`μ(θ) · p(0) π₀(θ') σ₀(s₀|θ') ≤ μ(θ') · π₀(θ) σ₀(s₀|θ)` for all states `θ, θ'`. -/
theorem recvBelief_init_le_ennreal {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (hp0 : p 0 ≠ 0) (hR : (recvInfo p [(σ₀, s₀)]).Nonempty)
    (θ θ' : Θ) :
    ν (recvInfo p [(σ₀, s₀)]) {P | P.θ = θ} * (p 0 * (E.prior θ' * σ₀ θ' s₀)) ≤
      ν (recvInfo p [(σ₀, s₀)]) {P | P.θ = θ'} * (E.prior θ * σ₀ θ s₀) := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  set R := recvInfo p [x]
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  have hRΨ : R ⊆ Ψ := recvInfo_sub_initClass p x
  have hRF : R ⊆ feasibleSet p := hRΨ.trans hΨF
  have hΨne : Ψ.Nonempty := hR.mono hRΨ
  set n : ℕ → ENNReal := fun t => ν Ψ (nodeSet p θ t [x])
  set n' := ν Ψ (nodeSet p θ' 0 [x])
  have hcross : ∀ t, n t * (σ₀ θ' s₀ * (E.prior θ' * p 0)) = n' * (σ₀ θ s₀ * (E.prior θ * p t)) := by
    intro t
    have := init_cross hν hind σ₀ s₀ hΨne θ θ' t 0
    rw [hind.root, hind.root] at this
    exact this
  -- the θ-part of the information set is covered by the θ-nodes
  have hcov : R ∩ {P | P.θ = θ} ⊆ ⋃ t, nodeSet p θ t [x] := by
    intro P ⟨hPR, hPθ⟩
    exact Set.mem_iUnion.2 ⟨P.t, (hRΨ hPR).1, hPθ, rfl, (hRΨ hPR).2⟩
  have hup : ν Ψ (R ∩ {P | P.θ = θ}) ≤ ∑' t, n t := by
    rw [← cpsM_apply hν hΨF hΨne]
    refine (measure_mono hcov).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
    simp only [n, cpsM_apply]
  have hsum : (∑' t, n t) * (p 0 * (E.prior θ' * σ₀ θ' s₀)) = n' * (E.prior θ * σ₀ θ s₀) := by
    rw [← ENNReal.tsum_mul_right]
    have : ∀ t, n t * (p 0 * (E.prior θ' * σ₀ θ' s₀)) = n' * (E.prior θ * σ₀ θ s₀) * p t := by
      intro t
      calc n t * (p 0 * (E.prior θ' * σ₀ θ' s₀)) = n t * (σ₀ θ' s₀ * (E.prior θ' * p 0)) := by ring
        _ = n' * (σ₀ θ s₀ * (E.prior θ * p t)) := hcross t
        _ = n' * (E.prior θ * σ₀ θ s₀) * p t := by ring
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hlow : n' ≤ ν Ψ (R ∩ {P | P.θ = θ'}) :=
    cps_mono hν hΨF hΨne (node0_sub_recvInfo p x θ')
  have key : ν Ψ (R ∩ {P | P.θ = θ}) * (p 0 * (E.prior θ' * σ₀ θ' s₀)) ≤
      ν Ψ (R ∩ {P | P.θ = θ'}) * (E.prior θ * σ₀ θ s₀) := by
    calc _ ≤ (∑' t, n t) * (p 0 * (E.prior θ' * σ₀ θ' s₀)) := by gcongr
      _ = n' * (E.prior θ * σ₀ θ s₀) := hsum
      _ ≤ _ := by gcongr
  -- divide by ν(R | Ψ)
  have hch : ∀ θ'', ν R {P | P.θ = θ''} * ν Ψ R = ν Ψ (R ∩ {P | P.θ = θ''}) := by
    intro θ''
    rw [cps_inter hν hRF hR, Set.inter_comm]
    exact hν.chain _ R Ψ Set.inter_subset_left hRΨ hΨF hR
  obtain ⟨P1, hP1⟩ := hR
  have hpos : ν Ψ R ≠ 0 := by
    have hq1 : σ₀ P1.θ s₀ ≠ 0 := by
      obtain ⟨hf, hd⟩ := hP1
      have hhs : P1.hs ≠ [] := hf.2.1
      obtain ⟨y, rest, hyr⟩ := List.exists_cons_of_ne_nil hhs
      rw [hyr] at hd
      simp only [disclosed, List.cons.injEq] at hd
      have := hf.2.2.2.1 y (by rw [hyr]; exact List.mem_cons_self)
      rw [hd.1] at this; exact this
    have h0 := node0_pos hν hind σ₀ s₀ P1.θ hp0 hq1
    intro hz
    exact h0 (le_antisymm (hz ▸ cps_mono hν hΨF hΨne
      ((node0_sub_recvInfo p x P1.θ).trans Set.inter_subset_left)) zero_le)
  have htop : ν Ψ R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hΨF hΨne _)
  rw [← hch, ← hch] at key
  have key2 : ν R {P | P.θ = θ} * (p 0 * (E.prior θ' * σ₀ θ' s₀)) * ν Ψ R ≤
      ν R {P | P.θ = θ'} * (E.prior θ * σ₀ θ s₀) * ν Ψ R := by
    calc _ = ν R {P | P.θ = θ} * ν Ψ R * (p 0 * (E.prior θ' * σ₀ θ' s₀)) := by ring
      _ ≤ ν R {P | P.θ = θ'} * ν Ψ R * (E.prior θ * σ₀ θ s₀) := key
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_left hpos htop).1 key2

/-- Real form of the belief bounds after an initial pair. -/
theorem recvBelief_init_le {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (hp0 : p 0 ≠ 0) (hR : (recvInfo p [(σ₀, s₀)]).Nonempty)
    (θ θ' : Θ) :
    recvBelief ν p [(σ₀, s₀)] θ * ((p 0).toReal * (E.π0 θ' * (σ₀ θ' s₀).toReal)) ≤
      recvBelief ν p [(σ₀, s₀)] θ' * (E.π0 θ * (σ₀ θ s₀).toReal) := by
  have hRF : recvInfo p [(σ₀, s₀)] ⊆ feasibleSet p := fun P hP => hP.1
  have key := recvBelief_init_le_ennreal hν hind σ₀ s₀ hp0 hR θ θ'
  have hfin : ν (recvInfo p [(σ₀, s₀)]) {P | P.θ = θ'} * (E.prior θ * σ₀ θ s₀) ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hRF hR _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
  have := ENNReal.toReal_mono hfin key
  simp only [ENNReal.toReal_mul] at this
  unfold recvBelief Environment.π0
  exact this

end Infra

end SelectiveDisclosure


/-! The sender's belief after an initial pair is the naive posterior. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- some node of a nonempty initial class carries positive conditional probability -/
theorem exists_init_node_pos {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (x : Experiment Θ × ℕ) (hΨne : (initClass p x).Nonempty) :
    ∃ i : ℕ × Θ, ν (initClass p x) (nodeSet p i.2 i.1 [x]) ≠ 0 := by
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  by_contra hall
  push_neg at hall
  have h1 : ν Ψ Ψ = 1 := hν.supported Ψ hΨF hΨne
  have h2 : cpsM hν Ψ hΨF hΨne (⋃ i : ℕ × Θ, nodeSet p i.2 i.1 [x]) = 0 := by
    rw [measure_iUnion_null_iff]
    intro i; rw [cpsM_apply]; exact hall i
  have h3 := measure_mono_null (initClass_cover p x) h2
  rw [cpsM_apply, h1] at h3
  exact one_ne_zero h3

theorem naiveLik_single (E : Environment Θ A) (x : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E [x] θ = E.π0 θ * (x.1 θ x.2).toReal := by
  simp [naiveLik]

/-- **Naive sender belief after an initial pair.** In any assessment whose CPS is induced by the
sender's strategy, at the sender's experimenting information set `(t, [(σ₀, s₀)])` reached right after
the initial pair, the sender's belief about the state is the naive posterior
`π₀(θ) σ₀(s₀ | θ) / Σ_θ' π₀(θ') σ₀(s₀ | θ')`, whether the pair is on or off the path. -/
theorem senderBelief_init_naive {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (t : ℕ) (hSI : (senderInfo p t [(σ₀, s₀)]).Nonempty)
    (θ : Θ) : senderBelief ν p t [(σ₀, s₀)] θ = naiveBelief E [(σ₀, s₀)] θ := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  set SI := senderInfo p t [x]
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  have hSIΨ : SI ⊆ Ψ := fun P hP => ⟨hP.1, hP.2.2⟩
  have hSIF : SI ⊆ feasibleSet p := hSIΨ.trans hΨF
  have hΨne : Ψ.Nonempty := hSI.mono hSIΨ
  have hNSI : ∀ θ, nodeSet p θ t [x] ⊆ SI := fun θ P hP => ⟨hP.1, hP.2.2.1, hP.2.2.2⟩
  have hfin : ∀ B C, B ⊆ feasibleSet p → B.Nonempty → ν B C ≠ ⊤ := fun B C hB hBn =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hBn C)
  obtain ⟨P0, hP0⟩ := hSI
  have hpt : p t ≠ 0 := by have := hP0.1.1; rw [hP0.2.1] at this; exact this
  -- a positive node of the class
  obtain ⟨⟨t1, θ1⟩, hpos1⟩ := exists_init_node_pos hν x hΨne
  have hN1ne : (nodeSet p θ1 t1 [x]).Nonempty := by
    rcases Set.eq_empty_or_nonempty (nodeSet p θ1 t1 [x]) with hc | hc
    · rw [hc] at hpos1; exact absurd (hν.empty Ψ hΨF hΨne) hpos1
    · exact hc
  obtain ⟨Q, hQ⟩ := hN1ne
  have hpt1 : p t1 ≠ 0 := by have := hQ.1.1; rw [hQ.2.2.1] at this; exact this
  have hq1 : σ₀ θ1 s₀ ≠ 0 := by
    have hmem : x ∈ Q.hs := by
      obtain ⟨r, hr⟩ := hQ.2.2.2; rw [← hr]; simp
    have := hQ.1.2.2.2.1 x hmem; rw [hQ.2.1] at this; exact this
  -- real quantities
  set n : Θ → ℝ := fun θ => (ν Ψ (nodeSet p θ t [x])).toReal with hn
  set L : Θ → ℝ := fun θ => naiveLik E [x] θ with hL
  have hLθ : ∀ θ, L θ = E.π0 θ * (σ₀ θ s₀).toReal := fun θ => naiveLik_single E x θ
  have hπ : ∀ θ, 0 < E.π0 θ := fun θ =>
    ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _)
  have hL1 : 0 < L θ1 := by
    rw [hLθ]; exact mul_pos (hπ θ1) (ENNReal.toReal_pos hq1 (PMF.apply_ne_top _ _))
  have hLnn : ∀ θ, 0 ≤ L θ := fun θ => by rw [hLθ]; exact mul_nonneg (hπ θ).le ENNReal.toReal_nonneg
  set N1 := (ν Ψ (nodeSet p θ1 t1 [x])).toReal
  have hN1 : 0 < N1 := ENNReal.toReal_pos hpos1 (hfin _ _ hΨF hΨne)
  have hp1 : 0 < (p t1).toReal := ENNReal.toReal_pos hpt1 (PMF.apply_ne_top _ _)
  have hp : 0 < (p t).toReal := ENNReal.toReal_pos hpt (PMF.apply_ne_top _ _)
  -- cross relations
  have hcross : ∀ θ, n θ * (L θ1 * (p t1).toReal) = N1 * (L θ * (p t).toReal) := by
    intro θ
    have h := init_cross hν hind σ₀ s₀ hΨne θ θ1 t t1
    rw [hind.root, hind.root] at h
    have h' := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_mul] at h'
    rw [hLθ, hLθ]
    unfold Environment.π0
    simp only [n, N1]
    linear_combination h'
  set c : ℝ := N1 * (p t).toReal / (L θ1 * (p t1).toReal) with hc
  have hcpos : 0 < c := by positivity
  have hnc : ∀ θ, n θ = c * L θ := by
    intro θ
    have h := hcross θ
    have hd : 0 < L θ1 * (p t1).toReal := by positivity
    rw [hc]; field_simp; linear_combination h
  -- conditioning on the sender's information set
  set s : Θ → ℝ := fun θ => (ν SI (nodeSet p θ t [x])).toReal with hs
  set W := (ν Ψ SI).toReal
  have hSIne : SI.Nonempty := ⟨P0, hP0⟩
  have hsW : ∀ θ, s θ * W = n θ := by
    intro θ
    rw [← ENNReal.toReal_mul, hν.chain _ SI Ψ (hNSI θ) hSIΨ hΨF hSIne]
  have hsum : ∑ θ, s θ = 1 := by
    simp only [s]
    rw [← ENNReal.toReal_sum (fun θ _ => hfin _ _ hSIF hSIne)]
    simp only [← cpsM_apply hν hSIF hSIne]
    rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
      fun P h1 h2 => hij (h1.2.1.symm.trans h2.2.1)) (fun _ _ => mset _)]
    have : (⋃ θ ∈ (Finset.univ : Finset Θ), nodeSet p θ t [x]) = SI := by
      ext P; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨θ, hP⟩; exact hNSI θ hP
      · intro hP; exact ⟨P.θ, hP.1, rfl, hP.2.1, hP.2.2⟩
    rw [this, cpsM_apply, hν.supported _ hSIF hSIne, ENNReal.toReal_one]
  have hW : W = c * ∑ θ, L θ := by
    have : (∑ θ, s θ) * W = ∑ θ, n θ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun θ _ => hsW θ
    rw [hsum, one_mul] at this
    rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ => hnc θ
  have hSL : 0 < ∑ θ, L θ :=
    lt_of_lt_of_le hL1 (Finset.single_le_sum (fun θ _ => hLnn θ) (Finset.mem_univ θ1))
  have hWpos : 0 < W := by rw [hW]; positivity
  show s θ = naiveLik E [x] θ / ∑ θ', naiveLik E [x] θ'
  have h1 := hsW θ
  rw [hnc, hW] at h1
  change s θ = L θ / ∑ θ', L θ'
  field_simp
  have hcne : c ≠ 0 := hcpos.ne'
  have := mul_left_cancel₀ hcne (by linear_combination h1 : c * (s θ * ∑ θ, L θ) = c * L θ)
  linarith

end Infra

end SelectiveDisclosure


/-! The sender's belief at every experimenting information set is the naive posterior. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem senderInfo_sub (p : PMF ℕ) (t : ℕ) (h : Hist Θ) : senderInfo p t h ⊆ feasibleSet p :=
  fun P hP => hP.1

theorem node_sub_senderInfo (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeSet p θ t h ⊆ senderInfo p t h := fun P hP => ⟨hP.1, hP.2.2.1, hP.2.2.2⟩

/-- the sender's beliefs at an information set sum to one -/
theorem senderBelief_sum {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (t : ℕ) (h : Hist Θ) (hSI : (senderInfo p t h).Nonempty) :
    ∑ θ, senderBelief ν p t h θ = 1 := by
  set SI := senderInfo p t h
  have hSIF : SI ⊆ feasibleSet p := senderInfo_sub p t h
  unfold senderBelief
  rw [← ENNReal.toReal_sum (fun θ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    (cps_le_one hν hSIF hSI _))]
  simp only [← cpsM_apply hν hSIF hSI]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
    fun P h1 h2 => hij (h1.2.1.symm.trans h2.2.1)) (fun _ _ => mset _)]
  have : (⋃ θ ∈ (Finset.univ : Finset Θ), nodeSet p θ t h) = SI := by
    ext P; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    constructor
    · rintro ⟨θ, hP⟩; exact node_sub_senderInfo p θ t h hP
    · intro hP; exact ⟨P.θ, hP.1, rfl, hP.2.1, hP.2.2⟩
  rw [this, cpsM_apply, hν.supported _ hSIF hSI, ENNReal.toReal_one]

/-- a probability vector proportional to a nonnegative vector with positive sum is its
normalisation -/
theorem eq_div_of_cross (a L : Θ → ℝ) (ha : ∑ θ, a θ = 1)
    (hc : ∀ θ θ', a θ * L θ' = a θ' * L θ) (hL : 0 < ∑ θ, L θ) (θ : Θ) :
    a θ = L θ / ∑ θ', L θ' := by
  rw [eq_div_iff hL.ne', Finset.mul_sum]
  calc ∑ θ', a θ * L θ' = ∑ θ', a θ' * L θ := Finset.sum_congr rfl fun θ' _ => hc θ θ'
    _ = (∑ θ', a θ') * L θ := (Finset.sum_mul _ _ _).symm
    _ = L θ := by rw [ha, one_mul]

/-- cross relation between the sender's beliefs at `(t, h)` and at `(t, h ++ [(σ, s)])` -/
theorem senderBelief_step_cross {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (t : ℕ) (h : Hist Θ) (σ : Experiment Θ) (s : ℕ) (hne : h ≠ []) (hlen : h.length ≤ t)
    (hSI : (senderInfo p t (h ++ [(σ, s)])).Nonempty) (θ θ' : Θ) :
    ν (senderInfo p t (h ++ [(σ, s)])) (nodeSet p θ t (h ++ [(σ, s)])) * σ θ' s *
        ν (senderInfo p t h) (nodeSet p θ' t h) =
      ν (senderInfo p t (h ++ [(σ, s)])) (nodeSet p θ' t (h ++ [(σ, s)])) * σ θ s *
        ν (senderInfo p t h) (nodeSet p θ t h) := by
  set h' := h ++ [(σ, s)]
  set SI := senderInfo p t h'
  set SI0 := senderInfo p t h
  have hSIF : SI ⊆ feasibleSet p := senderInfo_sub p t h'
  have hSI0F : SI0 ⊆ feasibleSet p := senderInfo_sub p t h
  have hsub : ∀ θ, nodeSet p θ t h' ⊆ nodeSet p θ t h := fun θ P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, (List.prefix_append h [(σ, s)]).trans hP.2.2.2⟩
  set X := nodeSet p θ t h
  set Y := nodeSet p θ' t h
  set X' := nodeSet p θ t h'
  set Y' := nodeSet p θ' t h'
  have hU : X' ∪ Y' ⊆ SI :=
    Set.union_subset (node_sub_senderInfo p θ t h') (node_sub_senderInfo p θ' t h')
  have hU0 : X ∪ Y ⊆ SI0 :=
    Set.union_subset (node_sub_senderInfo p θ t h) (node_sub_senderInfo p θ' t h)
  rcases Set.eq_empty_or_nonempty (X' ∪ Y') with hUe | hUne
  · have h1 : X' = ∅ := Set.subset_eq_empty Set.subset_union_left hUe
    have h2 : Y' = ∅ := Set.subset_eq_empty Set.subset_union_right hUe
    rw [h1, h2, hν.empty SI hSIF hSI, zero_mul, zero_mul, zero_mul, zero_mul]
  · have hSI0 : SI0.Nonempty := hUne.mono (hU.trans fun P hP =>
      ⟨hP.1, hP.2.1, (List.prefix_append h [(σ, s)]).trans hP.2.2⟩)
    have hV : (X ∪ Y).Nonempty := hUne.mono (Set.union_subset_union (hsub θ) (hsub θ'))
    have c1 := hν.chain X' (X' ∪ Y') SI Set.subset_union_left hU hSIF hUne
    have c2 := hν.chain Y' (X' ∪ Y') SI Set.subset_union_right hU hSIF hUne
    have c3 := hν.chain X (X ∪ Y) SI0 Set.subset_union_left hU0 hSI0F hV
    have c4 := hν.chain Y (X ∪ Y) SI0 Set.subset_union_right hU0 hSI0F hV
    have hodds := hind.odds_exp θ θ' t h σ s hne hlen
    unfold OddsCond at hodds
    rw [← c1, ← c2, ← c3, ← c4]
    calc ν (X' ∪ Y') X' * ν SI (X' ∪ Y') * σ θ' s * (ν (X ∪ Y) Y * ν SI0 (X ∪ Y))
        = (ν (X' ∪ Y') X' * σ θ' s * ν (X ∪ Y) Y) * (ν SI (X' ∪ Y') * ν SI0 (X ∪ Y)) := by
          ring
      _ = (ν (X' ∪ Y') Y' * σ θ s * ν (X ∪ Y) X) * (ν SI (X' ∪ Y') * ν SI0 (X ∪ Y)) := by
          rw [hodds]
      _ = _ := by ring

theorem naiveLik_append (E : Environment Θ A) (h : Hist Θ) (x : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E (h ++ [x]) θ = naiveLik E h θ * (x.1 θ x.2).toReal := by
  simp [naiveLik, List.map_append, List.prod_append, mul_assoc]

theorem naiveLik_sum_pos (E : Environment Θ A) (h : Hist Θ) (θ : Θ)
    (hh : ∀ x ∈ h, x.1 θ x.2 ≠ 0) : 0 < ∑ θ', naiveLik E h θ' :=
  lt_of_lt_of_le (naiveLik_pos E h θ hh)
    (Finset.single_le_sum (fun θ' _ => naiveLik_nonneg E h θ') (Finset.mem_univ θ))

/-- **Naive sender beliefs.** In any assessment whose CPS is induced by the sender's strategy, the
sender's belief at every experimenting information set `(t, h)`, `h ≠ []`, is the naive posterior
`π̂_h`: the sender's own history is never concealed from itself. -/
theorem senderBelief_naive {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (t : ℕ) (h : Hist Θ) (hne : h ≠ []) (hSI : (senderInfo p t h).Nonempty) (θ : Θ) :
    senderBelief ν p t h θ = naiveBelief E h θ := by
  induction h using List.reverseRecOn generalizing θ with
  | nil => exact absurd rfl hne
  | append_singleton h0 y ih =>
    rcases eq_or_ne h0 [] with h0e | h0ne
    · subst h0e
      obtain ⟨σ₀, s₀⟩ := y
      exact senderBelief_init_naive hν hind σ₀ s₀ t hSI θ
    obtain ⟨σ, s⟩ := y
    obtain ⟨P0, hP0⟩ := hSI
    have hSI0 : (senderInfo p t h0).Nonempty :=
      ⟨P0, hP0.1, hP0.2.1, (List.prefix_append h0 [(σ, s)]).trans hP0.2.2⟩
    have hlen : h0.length ≤ t := by
      have h1 := hP0.1.2.2.1
      have h2 := hP0.2.2.length_le
      rw [hP0.2.1] at h1
      simp at h2
      omega
    have hIH : ∀ θ, senderBelief ν p t h0 θ = naiveBelief E h0 θ := fun θ => ih h0ne hSI0 θ
    -- positivity of the naive likelihood of `h0 ++ [(σ, s)]` in the state of `P0`
    have hpos : ∀ x ∈ h0 ++ [(σ, s)], x.1 P0.θ x.2 ≠ 0 := fun x hx =>
      hP0.1.2.2.2.1 x (hP0.2.2.subset hx)
    have hL0 : 0 < ∑ θ', naiveLik E h0 θ' :=
      naiveLik_sum_pos E h0 P0.θ (fun x hx => hpos x (List.mem_append_left _ hx))
    have hL : 0 < ∑ θ', naiveLik E (h0 ++ [(σ, s)]) θ' := naiveLik_sum_pos E _ P0.θ hpos
    have hfin : ∀ B C, B ⊆ feasibleSet p → B.Nonempty → ν B C ≠ ⊤ := fun B C hB hBn =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hBn C)
    have hSI' : (senderInfo p t (h0 ++ [(σ, s)])).Nonempty := ⟨P0, hP0⟩
    refine eq_div_of_cross (senderBelief ν p t (h0 ++ [(σ, s)])) _
      (senderBelief_sum hν t _ hSI') ?_ hL θ
    intro θ1 θ2
    have hc := congrArg ENNReal.toReal
      (senderBelief_step_cross hν hind t h0 σ s h0ne hlen hSI' θ1 θ2)
    simp only [ENNReal.toReal_mul] at hc
    have e1 := hIH θ1
    have e2 := hIH θ2
    unfold senderBelief at e1 e2 ⊢
    rw [e1, e2] at hc
    unfold naiveBelief at hc
    rw [naiveLik_append, naiveLik_append]
    have hne0 : (∑ θ', naiveLik E h0 θ') ≠ 0 := hL0.ne'
    field_simp at hc
    simp only at hc ⊢
    linear_combination hc

end Infra

end SelectiveDisclosure


/-! Bounded support: the experimenting condition of `IsPEBE`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σE : Experiment Θ}
  {lx : Experiment Θ × ℕ → PMF A} {cc : Experiment Θ × ℕ → Θ → ℝ}
  {Jf : Hist Θ → Θ → Option A → ℝ} {th0 : Experiment Θ × ℕ → Θ}

theorem naiveBelief_unifs (h : Hist Θ) (k : ℕ) :
    naiveBelief E (h ++ List.replicate k (unifE, 0)) = naiveBelief E h := by
  have : ∀ θ, naiveLik E (h ++ List.replicate k (unifE, 0)) θ = naiveLik E h θ := fun θ => by
    rw [naiveLik_append]; simp [unifE, PMF.pure_apply]
  funext θ; unfold naiveBelief; simp only [this]

theorem last_ne_revE_of_chain {hs : Hist Θ} {s : ℕ} (hc : chainOut (ejAt E Jf) hs = some s) :
    ∃ z, hs.getLast? = some z ∧ z.1 ≠ revE := by
  obtain ⟨h', k, hne, rfl⟩ := chainOut_spec hc
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨(ejAt E Jf h', s), by simp, ejE_ne_revE E _ _⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [List.replicate_succ', ← List.append_assoc]
    exact ⟨(unifE, 0), by simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or],
      unifE_ne_revE E⟩

/-- type `N`'s equilibrium value state by state at chains and revealed histories -/
theorem eqN_lb_theta (H : HypB E p N σE lx cc Jf) {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE)
    {r : Hist Θ} (hlen : (x' :: r).length ≤ N) {θ : Θ} (hθ : θ ∈ St (x' :: r))
    (hcase : chainOut (ejAt E Jf) (x' :: r) ≠ none ∨ Revealed (x' :: r)) :
    LP.lpVal E (v0L E lx x') (naiveBelief E (x' :: r)) ≤
      expect ((GB E N σE lx cc Jf th0).contExp θ N (x' :: r))
        (recvValue E (αB E p N σE lx cc Jf th0)) := by
  refine le_expect_of_support _ (bdd_recvValue E _) fun h' hh => ?_
  obtain ⟨hs, D, hpre, hl, hp, hrun, hD, rfl⟩ := contExp_support _ θ N _ hh
  have hpos := hp (mem_St.1 hθ)
  have hlN : hs.length ≤ N + 1 := by omega
  obtain ⟨zs, rfl⟩ := hpre
  have hne' := recv_nonempty_of p H.hpN (by simp) hlN (mem_St.2 hpos) D
  simp only [List.cons_append] at hne' hD hrun hpos hlN ⊢
  obtain ⟨g, hg⟩ := disclosed_cons x' (r ++ zs) D
  rw [hg] at hne' ⊢
  rw [RB_off E p N σE lx cc Jf th0 H.hA1 H.hpN H.hmax hx hne', ← hg]
  by_cases hc : chainOut (ejAt E Jf) (x' :: r) ≠ none
  · rw [addRun_chainB E N σE (v0L E lx) cc Jf th0 θ _ (offHead_cons σE hx r) hc] at hrun
    have hzs := pure_ne hrun
    have hzs' : zs = List.replicate (N + 1 - (x' :: r).length) (unifE, 0) := by
      simpa using hzs
    subst hzs'
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hc
    have hcs : chainOut (ejAt E Jf) (x' :: (r ++ List.replicate (N + 1 - (x' :: r).length)
        (unifE, 0))) = some s := by
      rw [← List.cons_append, chainOut_unifs, hs]
    have hlen' : (x' :: (r ++ List.replicate (N + 1 - (x' :: r).length) (unifE, 0))).length =
        N + 1 := by simp at hlen ⊢; omega
    obtain ⟨z, hz1, hz2⟩ := last_ne_revE_of_chain hcs
    have hdisc := discB_fullchain E N σE (v0L E lx) cc Jf th0 (offHead_cons σE hx _) hlen' hcs hz2 hz1
    have hD' : D = if odecode (A := A) Θ s = none then ∅ else
        Finset.Icc 1 ((x' :: (r ++ List.replicate (N + 1 - (x' :: r).length) (unifE, 0))).length - 1) := by
      change discB E N σE (v0L E lx) cc Jf th0 N _ D ≠ 0 at hD
      rw [hdisc] at hD
      split_ifs at hD ⊢ <;> exact pure_ne hD
    subst hD'
    have := chain_ge E N (v0L E lx) Jf hlen' (mem_St.2 hpos) hcs (H.hJopt x' hx)
    rwa [← List.cons_append, naiveBelief_unifs] at this
  · have hrv : Revealed (x' :: r) := by
      rcases hcase with h1 | h1
      · exact absurd h1 hc
      · exact h1
    push Not at hc
    obtain ⟨θ', hθ'⟩ := hrv
    rw [addRun_of_stop _ θ N (nextB_N_rev E N σE Jf (offHead_cons σE hx r) hc ⟨θ', hθ'⟩)] at hrun
    have hzs := pure_ne hrun
    have hzs' : zs = [] := by simpa using hzs
    subst hzs'
    simp only [List.append_nil] at hD hpos hlN ⊢
    have hθθ : θ = θ' := by rw [hθ'] at hθ; simpa using hθ
    subst hθθ
    rw [naiveBelief_single_of E hθ', RtB_val_revealed E N σE (v0L E lx) cc Jf th0 hx (by omega)
      le_rfl hθ' (H.hc x') (fun θ => H.hfp1 x' θ hx) (fun θ => H.hfp0 x' θ hx) (H.hJopt x' hx)
      (fun hr0 => H.hv0rev x' θ hx (by rw [← hr0]; simpa using hθ')) hD]
    exact LP.lpVal_single_le E _ θ

end Bnd

end SelectiveDisclosure


/-! Bounded support: the experimenting condition of `IsPEBE`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σE : Experiment Θ}
  {lx : Experiment Θ × ℕ → PMF A} {cc : Experiment Θ × ℕ → Θ → ℝ}
  {Jf : Hist Θ → Θ → Option A → ℝ} {th0 : Experiment Θ × ℕ → Θ}

/-- the experimenting condition of `IsPEBE` -/
theorem exp_condB (H : HypB E p N σE lx cc Jf) {ν : ConditionalLaw (Play Θ)} (hcps : IsCPS p ν)
    (hind : IsInduced E p (GB E N σE lx cc Jf th0) ν)
    (t : ℕ) (h : Hist Θ) (hne : h ≠ []) (hS : (senderInfo p t h).Nonempty)
    (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αB E p N σE lx cc Jf th0) t h (senderBelief ν p t h) ≤
      contValueExp E (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) t h
        (senderBelief ν p t h) := by
  by_cases hcase : h.length = t + 1 ∨ t ≠ N ∨ ¬ OffHead σE h
  · unfold contValueExp
    refine Finset.sum_le_sum fun θ _ => ?_
    by_cases hb : senderBelief ν p t h θ = 0
    · simp [hb]
    obtain ⟨hpt, hl, hθ⟩ := node_of_belief hcps hS hb
    exact mul_le_mul_of_nonneg_left (eopt_thetaB H hne hpt hl hθ hcase σs') ENNReal.toReal_nonneg
  push Not at hcase
  obtain ⟨hl1, rfl, x', r, rfl, hx⟩ := hcase
  have hb : senderBelief ν p t (x' :: r) = naiveBelief E (x' :: r) :=
    funext (senderBelief_naive hcps hind t (x' :: r) hne hS)
  obtain ⟨P, hPF, hPt, hPpre⟩ := hS
  have hSt : (St (x' :: r)).Nonempty :=
    ⟨P.θ, mem_St.2 fun z hz => hPF.2.2.2.1 z (hPpre.subset hz)⟩
  have hlen : (x' :: r).length ≤ t := by
    have := hPpre.length_le; have := hPF.2.2.1; rw [hPt] at this; omega
  rw [hb]
  refine (typeN_dev_le E p t σE lx cc Jf th0 H.hA1 H.hpN H.hmax hx (by omega) hSt σs').trans ?_
  by_cases hcr : chainOut (ejAt E Jf) (x' :: r) ≠ none ∨ Revealed (x' :: r)
  · have hq := naiveBelief_simplex' E hSt
    unfold contValueExp
    calc LP.lpVal E (v0L E lx x') (naiveBelief E (x' :: r))
        = ∑ θ, naiveBelief E (x' :: r) θ * LP.lpVal E (v0L E lx x') (naiveBelief E (x' :: r)) := by
          rw [← Finset.sum_mul, hq.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun θ _ => by
          by_cases hθ : naiveBelief E (x' :: r) θ = 0
          · simp [hθ]
          exact mul_le_mul_of_nonneg_left (eqN_lb_theta H hx hlen (mem_St_of_naiveBelief E hθ) hcr)
            (hq.1 θ)
  · push Not at hcr
    obtain ⟨hJ, hopt⟩ := H.hJopt x' hx r hSt
    rw [← hopt]
    exact eqN_ge E p t σE lx cc Jf th0 H.hA1 H.hpN H.hmax hx hcr.1 hcr.2 hlen hSt hJ

end Bnd

end SelectiveDisclosure


/-! Bounded support: the split bound behind ex-ante optimality after an off-path head. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A)

theorem max_eq_mix {u v c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (h1 : u < v → c = 1) (h0 : v < u → c = 0) :
    max u v = c * v + (1 - c) * u := by
  rcases lt_trichotomy u v with h | h | h
  · rw [h1 h, max_eq_right h.le]; ring
  · subst h; rw [max_self]; ring
  · rw [h0 h, max_eq_left h.le]; ring

/-- **The split bound.** -/
theorem split_le {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) {p0 pm pN : ℝ} (hp0 : 0 ≤ p0) (hpm : 0 ≤ pm)
    (hpN : 0 ≤ pN) (hp1 : p0 + pm + pN = 1) {c : Θ → ℝ} (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1)
    {J : Θ → Option A → ℝ} (hJ : J ∈ LP.jointSet E q) {l : A → ℝ} (hl0 : ∀ a, 0 ≤ l a)
    (hl1 : ∑ a, l a = 1)
    (hpos : 0 < ∑ θ, numB p0 pm pN q c J θ)
    (hA : ∀ a, l a ≠ 0 → a ∈ E.Astar (fun θ => numB p0 pm pN q c J θ / ∑ θ', numB p0 pm pN q c J θ'))
    (hfp1 : ∀ θ, E.uState θ < ∑ a, l a * E.us a → c θ = 1)
    (hfp0 : ∀ θ, ∑ a, l a * E.us a < E.uState θ → c θ = 0) :
    p0 * (∑ a, l a * E.us a) + pm * ∑ θ, q θ * max (E.uState θ) (∑ a, l a * E.us a) +
      pN * LP.lpObj E (∑ a, l a * E.us a) J ≤ E.cavU q := by
  classical
  set v := ∑ a, l a * E.us a with hv
  set S := ∑ θ, numB p0 pm pN q c J θ with hS
  set β : Θ → ℝ := fun θ => numB p0 pm pN q c J θ / S with hβ
  have hJ0 := hJ.1
  have hmass0 : ∀ a, 0 ≤ LP.mass J (some a) := fun a => Finset.sum_nonneg fun θ _ => hJ0 θ _
  -- weights and beliefs indexed by `Option (Θ ⊕ A)`
  let w : Option (Θ ⊕ A) → ℝ := fun i => match i with
    | none => S
    | some (Sum.inl θ) => pm * (q θ * (1 - c θ))
    | some (Sum.inr a) => pN * LP.mass J (some a)
  let μ : Option (Θ ⊕ A) → Θ → ℝ := fun i => match i with
    | none => β
    | some (Sum.inl θ) => Pi.single θ 1
    | some (Sum.inr a) => fun θ => J θ (some a) / LP.mass J (some a)
  have hnum0 : ∀ θ, 0 ≤ numB p0 pm pN q c J θ := fun θ => by
    unfold numB
    exact add_nonneg (mul_nonneg (hq.1 θ) (add_nonneg hp0 (mul_nonneg hpm (hc θ).1)))
      (mul_nonneg hpN (hJ0 θ none))
  have hw0 : ∀ i, 0 ≤ w i := by
    rintro (_ | θ | a)
    · exact hpos.le
    · exact mul_nonneg hpm (mul_nonneg (hq.1 θ) (by linarith [(hc θ).2]))
    · exact mul_nonneg hpN (hmass0 a)
  have hrow : ∀ θ, J θ none + ∑ a, J θ (some a) = q θ := fun θ => by
    rw [← hJ.2.1 θ, Fintype.sum_option]
  have hbar : ∀ θ, ∑ i, w i * μ i θ = q θ := by
    intro θ
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [w, μ]
    have h1 : S * β θ = numB p0 pm pN q c J θ := by
      simp only [hβ]; field_simp
    have h2 : ∑ θ', pm * (q θ' * (1 - c θ')) * (Pi.single θ' 1 : Θ → ℝ) θ = pm * (q θ * (1 - c θ)) := by
      rw [Finset.sum_eq_single θ]
      · simp
      · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
      · simp
    have h3 : ∀ a, pN * LP.mass J (some a) * (J θ (some a) / LP.mass J (some a)) =
        pN * J θ (some a) := by
      intro a
      by_cases hm : LP.mass J (some a) = 0
      · have : J θ (some a) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => hJ0 θ (some a)).1 hm θ
            (Finset.mem_univ θ)
          exact this
        rw [hm, this]; simp
      · field_simp
    rw [h1, h2, Finset.sum_congr rfl fun a _ => h3 a, ← Finset.mul_sum]
    unfold numB
    have := hrow θ
    have hpm' : pm = 1 - p0 - pN := by linarith
    rw [← this]; subst hpm'; ring
  have hw1 : ∑ i, w i = 1 := by
    have := Finset.sum_congr rfl fun θ (_ : θ ∈ Finset.univ) => hbar θ
    rw [Finset.sum_comm] at this
    simp only [← Finset.mul_sum] at this
    rw [hq.2] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    rcases i with _ | θ | a
    · simp only [μ]
      rw [show ∑ θ, β θ = 1 by simp only [hβ]; rw [← Finset.sum_div, div_self hpos.ne']]; ring
    · simp only [μ, Finset.sum_pi_single', Finset.mem_univ, if_true, mul_one]
    · simp only [μ]
      have hm : LP.mass J (some a) ≠ 0 := fun h => hwi (by simp [w, h])
      rw [← Finset.sum_div, show (∑ i, J i (some a)) = LP.mass J (some a) from rfl, div_self hm]
      ring
  have hμ : ∀ i, w i ≠ 0 → μ i ∈ stdSimplex ℝ Θ := by
    rintro (_ | θ | a) hwi
    · refine ⟨fun θ => div_nonneg (hnum0 θ) hpos.le, ?_⟩
      simp only [μ, hβ]; rw [← Finset.sum_div, div_self hpos.ne']
    · refine ⟨fun θ' => ?_, ?_⟩
      · simp only [μ]; by_cases h : θ' = θ <;> simp [h]
      · simp only [μ, Finset.sum_pi_single', Finset.mem_univ, if_true]
    · have hm : LP.mass J (some a) ≠ 0 := fun h => hwi (by simp [w, h])
      have hmp : 0 < LP.mass J (some a) := lt_of_le_of_ne (hmass0 a) (Ne.symm hm)
      exact ⟨fun θ => div_nonneg (hJ0 θ _) hmp.le, by
        simp only [μ]
        rw [← Finset.sum_div, show (∑ i, J i (some a)) = LP.mass J (some a) from rfl, div_self hm]⟩
  refine le_trans ?_ (finmix_le_cavU E w μ hq hw0 hw1 hμ hbar)
  -- compare term by term
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [w, μ]
  have hvβ : v ≤ E.uBar β := mix_le_uBar E hl0 hl1 hA
  have hus : ∀ a, pN * LP.mass J (some a) * E.us a ≤
      pN * LP.mass J (some a) * E.uBar (fun θ => J θ (some a) / LP.mass J (some a)) := by
    intro a
    by_cases hm : LP.mass J (some a) = 0
    · simp [hm]
    have hmp : 0 < LP.mass J (some a) := lt_of_le_of_ne (hmass0 a) (Ne.symm hm)
    exact mul_le_mul_of_nonneg_left (us_le_uBar E (astar_of_obedient E hJ.2.2 hmp))
      (mul_nonneg hpN hmp.le)
  have hlp : LP.lpObj E v J = v * ∑ θ, J θ none + ∑ a, LP.mass J (some a) * E.us a := by
    unfold LP.lpObj LP.mass
    simp only [Fintype.sum_option, LP.val, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun θ a => J θ (some a) * E.us a)]
    congr 1
    · exact Finset.sum_congr rfl fun θ _ => by ring
  have hmax : ∀ θ, max (E.uState θ) v = c θ * v + (1 - c θ) * E.uState θ := fun θ =>
    max_eq_mix (hc θ) (hfp1 θ) (hfp0 θ)
  simp only [hmax, hlp]
  have hSexp : S = p0 + pm * ∑ θ, q θ * c θ + pN * ∑ θ, J θ none := by
    have : ∀ θ, numB p0 pm pN q c J θ = q θ * p0 + pm * (q θ * c θ) + pN * J θ none := fun θ => by
      unfold numB; ring
    simp only [hS, this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq.2, one_mul]
  have hst : ∀ θ, E.uBar (Pi.single θ 1) = E.uState θ := fun θ => rfl
  simp only [hst]
  have e1 : ∑ θ, q θ * (c θ * v + (1 - c θ) * E.uState θ) =
      v * ∑ θ, q θ * c θ + ∑ θ, q θ * (1 - c θ) * E.uState θ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have e2 : ∑ θ, pm * (q θ * (1 - c θ)) * E.uState θ = pm * ∑ θ, q θ * (1 - c θ) * E.uState θ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ => by ring
  have e3 : ∑ a, pN * LP.mass J (some a) * E.us a = pN * ∑ a, LP.mass J (some a) * E.us a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have key : p0 * v + pm * ∑ θ, q θ * (c θ * v + (1 - c θ) * E.uState θ) +
      pN * (v * ∑ θ, J θ none + ∑ a, LP.mass J (some a) * E.us a) =
      S * v + ∑ θ, pm * (q θ * (1 - c θ)) * E.uState θ +
        ∑ a, pN * LP.mass J (some a) * E.us a := by
    rw [e1, e2, e3, hSexp]; ring
  rw [key, add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hvβ hpos.le)
    (add_le_add le_rfl (Finset.sum_le_sum fun a _ => hus a))

end Bnd

end SelectiveDisclosure


/-! Bounded support: deviation bounds after an initial pair, type by type. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σE : Experiment Θ}
  {lx : Experiment Θ × ℕ → PMF A} {cc : Experiment Θ × ℕ → Θ → ℝ}
  {Jf : Hist Θ → Θ → Option A → ℝ} {th0 : Experiment Θ × ℕ → Θ}

variable (E p N σE lx) in
open Classical in
/-- the type-`t` value bound after the initial pair `x'` (per unit of probability of `x'`) -/
noncomputable def kB (t : ℕ) (x' : Experiment Θ × ℕ) : ℝ :=
  if x'.1 = σE then E.uBar (postOf E.π0 x'.1 x'.2)
  else if t = 0 then v0L E lx x'
  else if t = N then LP.lpVal E (v0L E lx x') (postOf E.π0 x'.1 x'.2)
  else ∑ θ, postOf E.π0 x'.1 x'.2 θ * max (E.uState θ) (v0L E lx x')

/-- revealing types: state-by-state deviation bound -/
theorem devmid (H : HypB E p N σE lx cc Jf) {θ : Θ} {t : ℕ} (htN : t + 1 ≤ N) (hpt : p t ≠ 0)
    {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) {r : Hist Θ} (hlen : (x' :: r).length ≤ t + 1)
    (hθ : θ ∈ St (x' :: r)) (σs' : SenderStrategy Θ) :
    expect (σs'.contExp θ t (x' :: r)) (recvValue E (αB E p N σE lx cc Jf th0)) ≤
      max (E.uState θ) (v0L E lx x') := by
  refine expect_contExp_le E _ σs' θ t _ hlen (mem_St.1 hθ) _ fun hs D hpre hl hp => ?_
  obtain ⟨zs, rfl⟩ := hpre
  rw [List.cons_append] at hl hp ⊢
  have hne' := recv_nonempty_of p hpt (List.cons_ne_nil _ _) hl (mem_St.2 hp) D
  obtain ⟨g, hg⟩ := disclosed_cons x' (r ++ zs) D
  rw [hg] at hne' ⊢
  rw [RB_off E p N σE lx cc Jf th0 H.hA1 H.hpN H.hmax hx hne', ← hg]
  exact RtB_le_max_rev E N (v0L E lx) (by omega) (mem_St.2 hp) D

theorem postOf_mul {x' : Experiment Θ × ℕ} (hm : probOut E.π0 x'.1 x'.2 ≠ 0) (θ : Θ) :
    E.π0 θ * (x'.1 θ x'.2).toReal = probOut E.π0 x'.1 x'.2 * postOf E.π0 x'.1 x'.2 θ := by
  unfold postOf; change _ = probOut E.π0 x'.1 x'.2 * (_ / probOut E.π0 x'.1 x'.2); field_simp

theorem mem_St_of_w {x' : Experiment Θ × ℕ} {θ : Θ} (h : E.π0 θ * (x'.1 θ x'.2).toReal ≠ 0) :
    θ ∈ St [x'] := mem_St.2 (by
  intro y hy; simp only [List.mem_singleton] at hy; subst hy
  intro h0; apply h; simp [h0])

/-- **Deviation bound after an initial pair.** -/
theorem head_dev_le (H : HypB E p N σE lx cc Jf) (σs' : SenderStrategy Θ) {t : ℕ} (hpt : p t ≠ 0)
    (x' : Experiment Θ × ℕ) :
    ∑ θ, E.π0 θ * (x'.1 θ x'.2).toReal *
        expect (σs'.contExp θ t [x']) (recvValue E (αB E p N σE lx cc Jf th0)) ≤
      probOut E.π0 x'.1 x'.2 * kB E N σE lx t x' := by
  have hπ := prior_simplex E
  set m := probOut E.π0 x'.1 x'.2 with hm
  set R := recvValue E (αB E p N σE lx cc Jf th0)
  by_cases hm0 : m = 0
  · rw [hm0, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun θ _ => ?_)
    rw [term_eq_zero hπ hm0 θ, zero_mul]
  have hpost := postOf_simplex hπ hm0
  have hmpos : 0 < m := lt_of_le_of_ne (probOut_nonneg hπ _ _) (Ne.symm hm0)
  have hw : ∀ θ, E.π0 θ * (x'.1 θ x'.2).toReal = m * postOf E.π0 x'.1 x'.2 θ :=
    postOf_mul hm0
  simp only [hw, mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hmpos.le
  have hpS : ∀ θ, postOf E.π0 x'.1 x'.2 θ ≠ 0 → θ ∈ St [x'] := fun θ h =>
    mem_St_of_w (by rw [hw]; exact mul_ne_zero hm0 h)
  have htN : t ≤ N := by by_contra hc; exact hpt (H.hmax t (by omega))
  unfold kB
  by_cases hx : x'.1 = σE
  · rw [if_pos hx]
    calc ∑ θ, postOf E.π0 x'.1 x'.2 θ * expect (σs'.contExp θ t [x']) R
        ≤ ∑ θ, postOf E.π0 x'.1 x'.2 θ * E.uBar (postOf E.π0 x'.1 x'.2) :=
          Finset.sum_le_sum fun θ _ => by
            by_cases hθ : postOf E.π0 x'.1 x'.2 θ = 0
            · simp [hθ]
            refine mul_le_mul_of_nonneg_left ?_ (hpost.1 θ)
            refine expect_contExp_le E _ σs' θ t _ (by simp) (mem_St.1 (hpS θ hθ)) _
              fun hs D hpre hl hp => ?_
            obtain ⟨zs, rfl⟩ := hpre
            rw [List.cons_append] at hl hp ⊢
            have := dopt_onB (th0 := th0) H hx hpt hl (mem_St.2 hp) D
            rwa [naiveBelief_single] at this
      _ = E.uBar (postOf E.π0 x'.1 x'.2) := by rw [← Finset.sum_mul, hpost.2, one_mul]
  rw [if_neg hx]
  by_cases ht0 : t = 0
  · subst ht0
    rw [if_pos rfl]
    calc ∑ θ, postOf E.π0 x'.1 x'.2 θ * expect (σs'.contExp θ 0 [x']) R
        = ∑ θ, postOf E.π0 x'.1 x'.2 θ * v0L E lx x' := Finset.sum_congr rfl fun θ _ => by
          rw [contExp_full _ θ (by simp)]
          unfold SenderStrategy.contDisc
          rw [expect_map _ _ (bdd_recvValue E _)]
          have : (R ∘ disclosed [x']) = fun _ => v0L E lx x' := by
            funext D; simp only [Function.comp, disclosed_single']
            exact RB_head E p N σE lx cc Jf th0 hx
          rw [this, expect_const]
      _ = v0L E lx x' := by rw [← Finset.sum_mul, hpost.2, one_mul]
      _ ≤ v0L E lx x' := le_rfl
  rw [if_neg ht0]
  by_cases htN' : t = N
  · subst htN'
    rw [if_pos rfl]
    obtain ⟨θ0, hθ0⟩ : ∃ θ, postOf E.π0 x'.1 x'.2 θ ≠ 0 := by
      by_contra hc; push Not at hc; have := hpost.2; simp [hc] at this
    have hS : (St [x']).Nonempty := ⟨θ0, hpS θ0 hθ0⟩
    have := typeN_dev_le E p t σE lx cc Jf th0 H.hA1 H.hpN H.hmax hx (r := []) (by simp)
      hS σs'
    rw [naiveBelief_single] at this
    exact this
  · rw [if_neg htN']
    exact Finset.sum_le_sum fun θ _ => by
      by_cases hθ : postOf E.π0 x'.1 x'.2 θ = 0
      · simp [hθ]
      exact mul_le_mul_of_nonneg_left (devmid H (by omega) hpt hx (by simp) (hpS θ hθ) σs')
        (hpost.1 θ)

end Bnd

end SelectiveDisclosure


/-! Bounded support: the ex-ante bound `senderPayoff ≤ V̄`, given the per-head split bound. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σE : Experiment Θ}
  {lx : Experiment Θ × ℕ → PMF A} {cc : Experiment Θ × ℕ → Θ → ℝ}
  {Jf : Hist Θ → Θ → Option A → ℝ} {th0 : Experiment Θ × ℕ → Θ}

theorem tsum_bdd_range (H : HypB E p N σE lx cc Jf) (f : ℕ → ℝ) :
    ∑' t, (p t).toReal * f t = ∑ t ∈ Finset.range (N + 1), (p t).toReal * f t := by
  refine tsum_eq_sum fun t ht => ?_
  simp only [Finset.mem_range, not_lt] at ht
  rw [H.hmax t (by omega)]; simp

theorem expect_fsum {X ι : Type*} (q : PMF X) (S : Finset ι) (f : ι → X → ℝ) (hf : ∀ i, Bdd (f i)) :
    expect q (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, expect q (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i _ => summable_mul q (hf i)

theorem bdd_fsum {X ι : Type*} (S : Finset ι) (f : ι → X → ℝ) (hf : ∀ i, Bdd (f i)) :
    Bdd (fun x => ∑ i ∈ S, f i x) := by
  choose C hC using hf
  exact ⟨∑ i ∈ S, C i, fun x => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hC i x)⟩

/-- **Ex-ante bound (bounded support).** -/
theorem payoff_leB (H : HypB E p N σE lx cc Jf)
    (hk : ∀ x' : Experiment Θ × ℕ, probOut E.π0 x'.1 x'.2 ≠ 0 →
      ∑ t ∈ Finset.range (N + 1), (p t).toReal * kB E N σE lx t x' ≤
        E.cavU (postOf E.π0 x'.1 x'.2))
    (σs' : SenderStrategy Θ) :
    senderPayoff E p σs' (αB E p N σE lx cc Jf th0) ≤ E.Vbar := by
  have hπ := prior_simplex E
  set R := recvValue E (αB E p N σE lx cc Jf th0) with hRdef
  have hR : Bdd R := bdd_recvValue E _
  set B := usBound E with hB
  have hRb : ∀ h, |R h| ≤ B := fun h => abs_recvValue_le E _ h
  set V : Θ → ℕ → Experiment Θ → ℕ → ℝ := fun θ t σ0 s =>
    expect (σs'.contExp θ t [(σ0, s)]) R with hV
  have hVb : ∀ θ t σ0 s, |V θ t σ0 s| ≤ B := fun θ t σ0 s => abs_expect_le _ hRb
  set W : ℕ → Experiment Θ → ℕ → ℝ := fun t σ0 s =>
    ∑ θ, E.π0 θ * (σ0 θ s).toReal * V θ t σ0 s with hW
  have hWb : ∀ t σ0 s, |W t σ0 s| ≤ probOut E.π0 σ0 s * B := fun t σ0 s => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold probOut
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hπ.1 θ), abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hVb θ t σ0 s) (mul_nonneg (hπ.1 θ) ENNReal.toReal_nonneg)
  have hWsum : ∀ t σ0, Summable (W t σ0) := fun t σ0 =>
    Summable.of_norm_bounded ((summable_probOut E.π0 σ0).mul_right B) fun s => by
      rw [Real.norm_eq_abs]; exact hWb t σ0 s
  have hWswap : ∀ t σ0, ∑' s, W t σ0 s =
      ∑ θ, E.π0 θ * ∑' s, (σ0 θ s).toReal * V θ t σ0 s := fun t σ0 => by
    simp only [hW]
    rw [Summable.tsum_finsetSum fun θ _ =>
      ((summable_mul (σ0 θ) ⟨B, fun s => hVb θ t σ0 s⟩).mul_left (E.π0 θ)).congr fun s => by ring]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← tsum_mul_left]; congr 1; funext s; ring
  -- per initial experiment
  set Y : Experiment Θ → ℝ := fun σ0 =>
    ∑ t ∈ Finset.range (N + 1), (p t).toReal * ∑' s, W t σ0 s with hY
  have hσ0 : ∀ σ0, Y σ0 ≤ E.Vbar := by
    intro σ0
    have hswap : Y σ0 = ∑' s, ∑ t ∈ Finset.range (N + 1), (p t).toReal * W t σ0 s := by
      rw [Summable.tsum_finsetSum fun t _ => (hWsum t σ0).mul_left _]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [tsum_mul_left]
    rw [hswap, ← cavU_prior]
    refine le_trans ?_ (cavU_jensen E hπ σ0)
    refine Summable.tsum_le_tsum (fun s => ?_) ?_ ?_
    · by_cases hm : probOut E.π0 σ0 s = 0
      · rw [hm, zero_mul]
        refine le_of_eq (Finset.sum_eq_zero fun t _ => ?_)
        have : W t σ0 s = 0 := Finset.sum_eq_zero fun θ _ => by
          rw [term_eq_zero hπ hm θ, zero_mul]
        rw [this, mul_zero]
      calc ∑ t ∈ Finset.range (N + 1), (p t).toReal * W t σ0 s
          ≤ ∑ t ∈ Finset.range (N + 1), (p t).toReal *
              (probOut E.π0 σ0 s * kB E N σE lx t (σ0, s)) :=
            Finset.sum_le_sum fun t _ => by
              by_cases hpt : p t = 0
              · simp [hpt]
              exact mul_le_mul_of_nonneg_left (head_dev_le (th0 := th0) H σs' hpt (σ0, s))
                ENNReal.toReal_nonneg
        _ = probOut E.π0 σ0 s *
              ∑ t ∈ Finset.range (N + 1), (p t).toReal * kB E N σE lx t (σ0, s) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ probOut E.π0 σ0 s * E.cavU (postOf E.π0 σ0 s) :=
            mul_le_mul_of_nonneg_left (hk (σ0, s) hm) (probOut_nonneg hπ _ s)
    · exact summable_sum fun t _ => (hWsum t σ0).mul_left _
    · refine Summable.of_norm_bounded ((summable_probOut E.π0 σ0).mul_right B) fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hπ _ s)]
      by_cases hP : probOut E.π0 σ0 s = 0
      · simp [hP]
      · exact mul_le_mul_of_nonneg_left (abs_cavU_le' E (postOf_simplex hπ hP))
          (probOut_nonneg hπ _ s)
  have hYb : ∀ σ0, |Y σ0| ≤ ∑ t ∈ Finset.range (N + 1), B := fun σ0 => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have h1 : |∑' s, W t σ0 s| ≤ B := by
      have hs := (summable_probOut E.π0 σ0).mul_right B
      have hWa : Summable fun s => ‖W t σ0 s‖ :=
        Summable.of_nonneg_of_le (fun s => norm_nonneg _)
          (fun s => by rw [Real.norm_eq_abs]; exact hWb t σ0 s) hs
      have h2 := norm_tsum_le_tsum_norm hWa
      rw [Real.norm_eq_abs] at h2
      refine h2.trans ((Summable.tsum_le_tsum (fun s => by rw [Real.norm_eq_abs]; exact hWb t σ0 s)
        hWa hs).trans_eq ?_)
      rw [tsum_mul_right, tsum_probOut hπ, one_mul]
    calc (p t).toReal * |∑' s, W t σ0 s| ≤ 1 * B :=
          mul_le_mul (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one t)) h1 (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  -- rewrite the payoff
  have hlaw : ∀ θ t, expect (σs'.recvLaw θ t) R =
      expect σs'.init (fun σ0 => ∑' s, (σ0 θ s).toReal * V θ t σ0 s) := by
    intro θ t
    unfold SenderStrategy.recvLaw
    rw [expect_bind _ _ hR]
    congr 1; funext σ0
    rw [expect_bind _ _ hR]; rfl
  have hinner : ∀ θ t σ0, |∑' s, (σ0 θ s).toReal * V θ t σ0 s| ≤ B := fun θ t σ0 =>
    abs_expect_le (σ0 θ) fun s => hVb θ t σ0 s
  unfold senderPayoff
  calc ∑ θ, E.π0 θ * ∑' t, (p t).toReal * expect (σs'.recvLaw θ t) R
      = ∑ θ, E.π0 θ * ∑ t ∈ Finset.range (N + 1), (p t).toReal *
          expect σs'.init (fun σ0 => ∑' s, (σ0 θ s).toReal * V θ t σ0 s) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [tsum_bdd_range H]; simp only [hlaw]
    _ = ∑ θ, ∑ t ∈ Finset.range (N + 1), expect σs'.init
          (fun σ0 => (E.π0 θ * (p t).toReal) * ∑' s, (σ0 θ s).toReal * V θ t σ0 s) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [expect_smul]; ring
    _ = expect σs'.init (fun σ0 => ∑ θ, ∑ t ∈ Finset.range (N + 1),
          (E.π0 θ * (p t).toReal) * ∑' s, (σ0 θ s).toReal * V θ t σ0 s) := by
        rw [expect_fsum _ Finset.univ _ fun θ => bdd_fsum _ _ fun t => ⟨|E.π0 θ * (p t).toReal| * B,
          fun σ0 => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner θ t σ0) (abs_nonneg _)⟩]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [expect_fsum _ _ _ fun t => ⟨|E.π0 θ * (p t).toReal| * B,
          fun σ0 => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner θ t σ0) (abs_nonneg _)⟩]
    _ = expect σs'.init Y := by
        congr 1; funext σ0
        simp only [hY]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hWswap t σ0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => by ring
    _ ≤ E.Vbar := by
        refine expect_le_of_support _ ⟨_, hYb⟩ fun σ0 _ => hσ0 σ0

end Bnd

end SelectiveDisclosure


/-! Bounded support: the per-head split bound `Σ_t p_t k_t(x') ≤ cav ū(π̂_{x'})`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σE : Experiment Θ}
  {lx : Experiment Θ × ℕ → PMF A} {cc : Experiment Θ × ℕ → Θ → ℝ}
  {Jf : Hist Θ → Θ → Option A → ℝ} {th0 : Experiment Θ × ℕ → Θ}

/-- the middle weight as a finite sum -/
theorem prevMass_toReal (H : HypB E p N σE lx cc Jf) :
    (prevMass p N).toReal =
      ∑ t ∈ Finset.range (N + 1), if t = 0 ∨ t = N then 0 else (p t).toReal := by
  unfold prevMass
  rw [tsum_eq_sum (s := Finset.range (N + 1)) fun t ht => by
    simp only [Finset.mem_range, not_lt] at ht
    rw [H.hmax t (by omega)]; simp]
  rw [ENNReal.toReal_sum fun t _ => by split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp

theorem psum_range (H : HypB E p N σE lx cc Jf) :
    ∑ t ∈ Finset.range (N + 1), (p t).toReal = 1 := by
  have := tsum_bdd_range H (fun _ => 1)
  simp only [mul_one] at this
  rw [← this, pmf_tsum_toReal]

theorem split_pt (hN : 1 ≤ N) (t : ℕ) (a b c : ℝ) :
    (p t).toReal * (if t = 0 then a else if t = N then b else c) =
      (if t = 0 then (p 0).toReal * a else 0) + (if t = N then (p N).toReal * b else 0) +
        (if t = 0 ∨ t = N then 0 else (p t).toReal) * c := by
  by_cases h0 : t = 0
  · subst h0; simp [show (0:ℕ) ≠ N by omega]
  by_cases hN' : t = N
  · subst hN'; simp [h0]
  simp [h0, hN']

theorem p_triple (H : HypB E p N σE lx cc Jf) (hN : 1 ≤ N) :
    (p 0).toReal + (prevMass p N).toReal + (p N).toReal = 1 := by
  have h := split_pt (p := p) hN
  have key : ∀ t, (p t).toReal = (if t = 0 then (p 0).toReal else 0) +
      (if t = N then (p N).toReal else 0) + (if t = 0 ∨ t = N then 0 else (p t).toReal) := by
    intro t
    have := h t 1 1 1
    simp only [mul_one] at this
    rw [← this]; split_ifs <;> simp
  rw [← psum_range H, prevMass_toReal H]
  rw [Finset.sum_congr rfl fun t _ => key t, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega)]; ring

theorem sum_kB_off (H : HypB E p N σE lx cc Jf) (hN : 1 ≤ N) {x' : Experiment Θ × ℕ}
    (hx : x'.1 ≠ σE) :
    ∑ t ∈ Finset.range (N + 1), (p t).toReal * kB E N σE lx t x' =
      (p 0).toReal * v0L E lx x' +
        (prevMass p N).toReal * ∑ θ, postOf E.π0 x'.1 x'.2 θ * max (E.uState θ) (v0L E lx x') +
        (p N).toReal * LP.lpVal E (v0L E lx x') (postOf E.π0 x'.1 x'.2) := by
  unfold kB
  simp only [if_neg hx]
  rw [Finset.sum_congr rfl fun t _ => split_pt hN t _ _ _, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.sum_mul,
    ← prevMass_toReal H]
  simp only [Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega)]; ring

theorem sum_naiveLik_single (x' : Experiment Θ × ℕ) :
    ∑ θ, naiveLik E [x'] θ = probOut E.π0 x'.1 x'.2 := by
  simp only [Unb.naiveLik_single]; rfl

/-- **The per-head split bound.** -/
theorem hk_ofB (H : HypB E p N σE lx cc Jf) (hN : 1 ≤ N) (hp0 : p 0 ≠ 0)
    (hlxA : ∀ x' : Experiment Θ × ℕ, x'.1 ≠ σE → ¬ Revealed [x'] → ∀ a, lx x' a ≠ 0 →
      a ∈ E.Astar (betaSelB E p N x' (cc x') (Jf [x'])))
    (x' : Experiment Θ × ℕ) (hm : probOut E.π0 x'.1 x'.2 ≠ 0) :
    ∑ t ∈ Finset.range (N + 1), (p t).toReal * kB E N σE lx t x' ≤
      E.cavU (postOf E.π0 x'.1 x'.2) := by
  have hπ := prior_simplex E
  have hq := postOf_simplex hπ hm
  set q := postOf E.π0 x'.1 x'.2 with hqdef
  by_cases hx : x'.1 = σE
  · have : ∀ t, kB E N σE lx t x' = E.uBar q := fun t => by unfold kB; rw [if_pos hx]
    simp only [this]
    rw [← Finset.sum_mul, psum_range H, one_mul]
    exact uBar_le_cavU E hq
  rw [sum_kB_off H hN hx]
  have hp0' : 0 ≤ (p 0).toReal := ENNReal.toReal_nonneg
  have hpm' : 0 ≤ (prevMass p N).toReal := ENNReal.toReal_nonneg
  have hpN' : 0 ≤ (p N).toReal := ENNReal.toReal_nonneg
  have h1 := p_triple H hN
  have hS : (St [x']).Nonempty := by
    obtain ⟨θ0, hθ0⟩ : ∃ θ, q θ ≠ 0 := by
      by_contra hc; push Not at hc; have := hq.2; simp [hc] at this
    exact ⟨θ0, mem_St_of_w (by
      rw [postOf_mul hm]; exact mul_ne_zero hm hθ0)⟩
  by_cases hr : Revealed [x']
  · obtain ⟨θr, hθr⟩ := hr
    have hqs : q = Pi.single θr 1 := by
      rw [hqdef, ← naiveBelief_single]; exact naiveBelief_single_of E hθr
    have hv := H.hv0rev x' θr hx hθr
    rw [← hqdef, hqs, hv]
    have hmid : ∑ θ, (Pi.single θr 1 : Θ → ℝ) θ * max (E.uState θ) (E.uState θr) = E.uState θr := by
      rw [Finset.sum_eq_single θr (fun θ _ hθ => by simp [hθ]) (by simp)]
      simp
    rw [hmid]
    have hN' := LP.lpVal_single_le E (E.uState θr) θr
    rw [max_self] at hN'
    have hc := uBar_le_cavU E (μ := Pi.single θr 1) (hqs ▸ hq)
    calc (p 0).toReal * E.uState θr + (prevMass p N).toReal * E.uState θr +
          (p N).toReal * LP.lpVal E (E.uState θr) (Pi.single θr 1)
        ≤ (p 0).toReal * E.uState θr + (prevMass p N).toReal * E.uState θr +
          (p N).toReal * E.uState θr := by gcongr
      _ = E.uState θr := by rw [← add_mul, ← add_mul, h1, one_mul]
      _ ≤ _ := hc
  -- non-revealed head
  obtain ⟨hJ, hJo⟩ := H.hJopt x' hx [] hS
  rw [naiveBelief_single] at hJ hJo
  rw [← hJo]
  have hv : v0L E lx x' = ∑ a, (lx x' a).toReal * E.us a := rfl
  rw [hv]
  have hZ : ∑ θ, naiveLik E [x'] θ ≠ 0 := by rw [sum_naiveLik_single]; exact hm
  refine split_le E hq hp0' hpm' hpN' h1 (H.hc x') hJ (fun a => ENNReal.toReal_nonneg)
    (by have := pmf_tsum_toReal (lx x'); rwa [tsum_fintype] at this)
    ?_ ?_ (fun θ h => H.hfp1 x' θ hx (by rw [hv]; exact h))
    (fun θ h => H.hfp0 x' θ hx (by rw [hv]; exact h))
  · calc (0 : ℝ) < (p 0).toReal * ∑ θ, q θ := by
          rw [hq.2, mul_one]
          exact ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)
      _ ≤ ∑ θ, numB (p 0).toReal (prevMass p N).toReal (p N).toReal q (cc x') (Jf [x']) θ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun θ _ => ?_
          unfold numB
          have := hq.1 θ
          have := (H.hc x' θ).1
          have := hJ.1 θ none
          nlinarith [mul_nonneg hpm' (H.hc x' θ).1, mul_nonneg (hq.1 θ) (mul_nonneg hpm' (H.hc x' θ).1)]
  · intro a ha
    have ha' : lx x' a ≠ 0 := fun h => ha (by simp [h])
    have := hlxA x' hx hr a ha'
    rw [betaSelB_nr E p N hr hZ] at this
    unfold betaB at this
    rwa [numBc_eq (H.hc x') (fun θ => hJ.1 θ none), naiveBelief_single] at this

end Bnd

end SelectiveDisclosure


/-! Bounded support, `p(0) > 0`: the choice of the data and the hypotheses `HypB`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra MeasureTheory

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]

section Data

variable (E : Environment Θ A) {p : PMF ℕ} (N : ℕ) (hp0 : p 0 ≠ 0)

/-- the receiver's mixed reply at the head `x'` (weights) -/
noncomputable def lB2 (x' : Experiment Θ × ℕ) : A → ℝ :=
  Classical.choose (fp2_exists E p N hp0 x')

/-- the concealment probabilities of the revealing types after `x'` -/
noncomputable def cB2 (x' : Experiment Θ × ℕ) : Θ → ℝ :=
  Classical.choose (Classical.choose_spec (fp2_exists E p N hp0 x'))

/-- the type-`N` recommendation joint at the head `x'` -/
noncomputable def JB2 (x' : Experiment Θ × ℕ) : Θ → Option A → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (fp2_exists E p N hp0 x')))

theorem B2_spec (x' : Experiment Θ × ℕ) :
    (∀ a, 0 ≤ lB2 E N hp0 x' a) ∧ ∑ a, lB2 E N hp0 x' a = 1 ∧
      (∀ θ, 0 ≤ cB2 E N hp0 x' θ ∧ cB2 E N hp0 x' θ ≤ 1) ∧
      JB2 E N hp0 x' ∈ LP.jointSet E (naiveBelief E [x']) ∧
      (∀ a, lB2 E N hp0 x' a ≠ 0 → a ∈ E.Astar (betaSelB E p N x' (cB2 E N hp0 x') (JB2 E N hp0 x'))) ∧
      (∀ θ, E.uState θ < ∑ a, lB2 E N hp0 x' a * E.us a → cB2 E N hp0 x' θ = 1) ∧
      (∀ θ, ∑ a, lB2 E N hp0 x' a * E.us a < E.uState θ → cB2 E N hp0 x' θ = 0) ∧
      (∀ J' ∈ LP.jointSet E (naiveBelief E [x']),
        LP.lpObj E (∑ a, lB2 E N hp0 x' a * E.us a) J' ≤
          LP.lpObj E (∑ a, lB2 E N hp0 x' a * E.us a) (JB2 E N hp0 x')) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (fp2_exists E p N hp0 x')))

theorem lB2_sum (x' : Experiment Θ × ℕ) : ∑ a, ENNReal.ofReal (lB2 E N hp0 x' a) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (B2_spec E N hp0 x').1 a), (B2_spec E N hp0 x').2.1,
    ENNReal.ofReal_one]

/-- the receiver's mixed reply at the head `x'` -/
noncomputable def lxB2 (x' : Experiment Θ × ℕ) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (lB2 E N hp0 x' a)) (lB2_sum E N hp0 x')

theorem lxB2_toReal (x' : Experiment Θ × ℕ) (a : A) :
    (lxB2 E N hp0 x' a).toReal = lB2 E N hp0 x' a := by
  simp [lxB2, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((B2_spec E N hp0 x').1 a)]

theorem v0L_B2 (x' : Experiment Θ × ℕ) :
    v0L E (lxB2 E N hp0) x' = ∑ a, lB2 E N hp0 x' a * E.us a := by
  unfold v0L; simp_rw [lxB2_toReal]

theorem lxB2_ne {x' : Experiment Θ × ℕ} {a : A} (h : lxB2 E N hp0 x' a ≠ 0) :
    lB2 E N hp0 x' a ≠ 0 := by
  intro h0; apply h; simp [lxB2, PMF.ofFintype_apply, h0]

theorem naiveBelief_nonneg_gen (h : Hist Θ) (θ : Θ) : 0 ≤ naiveBelief E h θ :=
  div_nonneg (naiveLik_nonneg' E h θ) (Finset.sum_nonneg fun θ _ => naiveLik_nonneg' E h θ)

/-- the recommendation joints: the fixed-point joint at a head, an optimal joint elsewhere -/
noncomputable def JfB : Hist Θ → Θ → Option A → ℝ
  | [] => fun _ _ => 0
  | [x'] => JB2 E N hp0 x'
  | x' :: y :: g => Classical.choose (LP.exists_opt E (v0L E (lxB2 E N hp0) x')
      (naiveBelief_nonneg_gen E (x' :: y :: g)))

theorem lpObj_opt_eq {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ LP.jointSet E b)
    (hopt : ∀ J' ∈ LP.jointSet E b, LP.lpObj E v J' ≤ LP.lpObj E v J) :
    LP.lpObj E v J = LP.lpVal E v b :=
  le_antisymm (LP.le_lpVal E hJ) (csSup_le ⟨_, J, hJ, rfl⟩ (by
    rintro _ ⟨J', hJ', rfl⟩; exact hopt J' hJ'))

theorem JfB_opt (x' : Experiment Θ × ℕ) (g : Hist Θ) :
    JfB E N hp0 (x' :: g) ∈ LP.jointSet E (naiveBelief E (x' :: g)) ∧
      LP.lpObj E (v0L E (lxB2 E N hp0) x') (JfB E N hp0 (x' :: g)) =
        LP.lpVal E (v0L E (lxB2 E N hp0) x') (naiveBelief E (x' :: g)) := by
  cases g with
  | nil =>
    have hs := B2_spec E N hp0 x'
    refine ⟨hs.2.2.2.1, ?_⟩
    simp only [JfB]
    rw [v0L_B2]
    exact lpObj_opt_eq E hs.2.2.2.1 hs.2.2.2.2.2.2.2
  | cons y g =>
    simp only [JfB]
    exact Classical.choose_spec (LP.exists_opt E (v0L E (lxB2 E N hp0) x')
      (naiveBelief_nonneg_gen E (x' :: y :: g)))

end Data

section Hyp

variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σstar : ProbabilityMeasure (Belief Θ)}

theorem hyp_B (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hp0 : p 0 ≠ 0) (hpN : p N ≠ 0) (hmax : ∀ t, N < t → p t = 0) :
    HypB E p N (σR E hA2) (lxB2 E N hp0) (cB2 E N hp0) (JfB E N hp0) where
  hA1 := hA1
  hpN := hpN
  hmax := hmax
  hc := fun x' => (B2_spec E N hp0 x').2.2.1
  hfp1 := fun x' θ hx h => (B2_spec E N hp0 x').2.2.2.2.2.1 θ (by rwa [v0L_B2] at h)
  hfp0 := fun x' θ hx h => (B2_spec E N hp0 x').2.2.2.2.2.2.1 θ (by rwa [v0L_B2] at h)
  hJopt := fun x' hx g hS => JfB_opt E N hp0 x' g
  hSC := fun x hx hS => by
    rw [naiveBelief_single, hx]
    exact σR_credible E hA2 hSC0 x.2
  hv0rev := fun x' θ hx hθ => by
    rw [v0L_B2]
    have hs := B2_spec E N hp0 x'
    have hA := hs.2.2.2.2.1
    rw [betaSelB_rev E p N hθ] at hA
    have hus : ∀ a, lB2 E N hp0 x' a ≠ 0 → E.us a = E.uState θ := fun a ha =>
      le_antisymm (us_le_uBar E (hA a ha))
        (by rw [← uLow_single E hA1 θ]; exact uLow_le_us' E (hA a ha))
    calc ∑ a, lB2 E N hp0 x' a * E.us a = ∑ a, lB2 E N hp0 x' a * E.uState θ :=
          Finset.sum_congr rfl fun a _ => by
            by_cases h : lB2 E N hp0 x' a = 0
            · simp [h]
            · rw [hus a h]
      _ = E.uState θ := by rw [← Finset.sum_mul, hs.2.1, one_mul]

end Hyp

end Bnd

end SelectiveDisclosure


/-! Bounded support, `p(0) > 0`: receiver optimality, equilibrium payoff, and the PEBE. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra MeasureTheory

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]

theorem St_nonempty_of_suppIn {h : Hist Θ} {μ : Θ → ℝ} (hμ : SuppIn (St h) μ) :
    (St h).Nonempty := by
  obtain ⟨⟨h0, h1⟩, hs⟩ := hμ
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  have : ∀ θ, μ θ = 0 := fun θ => by
    by_contra hθ; have := hs θ hθ; rw [hc] at this; simp at this
  simp [this] at h1

theorem numB_sum_pos {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {q : Θ → ℝ}
    (hq : q ∈ stdSimplex ℝ Θ) {c : Θ → ℝ} (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1)
    {J : Θ → Option A → ℝ} (hJ : ∀ θ, 0 ≤ J θ none) :
    0 < ∑ θ, numB p0 pm pN q c J θ := by
  calc (0 : ℝ) < p0 * ∑ θ, q θ := by rw [hq.2, mul_one]; exact hp0
    _ ≤ ∑ θ, numB p0 pm pN q c J θ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun θ _ => ?_
        unfold numB
        nlinarith [mul_nonneg (hq.1 θ) (mul_nonneg hpm (hc θ).1), mul_nonneg hpN (hJ θ)]

section Main

variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σstar : ProbabilityMeasure (Belief Θ)}

/-- the receiver condition -/
theorem recv_B (hA2 : E.IsUniqueOptimal σstar) (hp0 : p 0 ≠ 0) (hN : 1 ≤ N)
    (hmax : ∀ t, N < t → p t = 0) (th0 : Experiment Θ × ℕ → Θ) (h : Hist Θ)
    (hne : (recvInfo p h).Nonempty) (a : A)
    (ha : αB E p N (σR E hA2) (lxB2 E N hp0) (cB2 E N hp0) (JfB E N hp0) th0 h a ≠ 0) :
    a ∈ E.Astar (recvBelief (νB E p N (σR E hA2) (lxB2 E N hp0) (cB2 E N hp0) (JfB E N hp0) th0)
      p h) := by
  refine alphaB_opt E N (σR E hA2) (lxB2 E N hp0) _ h ?_ a ha
  rintro x rfl hx a' ha'
  have hs := B2_spec E N hp0 x
  have hA := hs.2.2.2.2.1 a' (lxB2_ne E N hp0 ha')
  have hsupp := suppIn_recvB E p N (σR E hA2) (lxB2 E N hp0) (cB2 E N hp0) (JfB E N hp0) th0 hne
  by_cases hr : Revealed [x]
  · obtain ⟨θ, hθ⟩ := hr
    rw [betaSelB_rev E p N hθ] at hA
    have hμ := simplex_single (hθ ▸ hsupp)
    rw [hμ]; exact hA
  · have hS := St_nonempty_of_suppIn hsupp
    have hZ := sum_naiveLik_pos E hS
    have hJ : JfB E N hp0 [x] ∈ LP.jointSet E (naiveBelief E [x]) := hs.2.2.2.1
    have hpos := numB_sum_pos (p0 := (p 0).toReal) (pm := (prevMass p N).toReal)
      (pN := (p N).toReal) (ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (naiveBelief_simplex' E hS) hs.2.2.1 (fun θ => hJ.1 θ none)
    have hb : recvBelief (νB E p N (σR E hA2) (lxB2 E N hp0) (cB2 E N hp0) (JfB E N hp0) th0) p [x] =
        fun θ => numB (p 0).toReal (prevMass p N).toReal (p N).toReal (naiveBelief E [x])
          (cB2 E N hp0 x) (JfB E N hp0 [x]) θ / ∑ θ', numB (p 0).toReal (prevMass p N).toReal
            (p N).toReal (naiveBelief E [x]) (cB2 E N hp0 x) (JfB E N hp0 [x]) θ' :=
      funext fun θ => recvBelief_headB_real E N (σR E hA2) (v0L E (lxB2 E N hp0)) (cB2 E N hp0)
        (JfB E N hp0) th0 hx hr p hN hmax hs.2.2.1 hJ hZ hpos θ
    have hJf : JfB E N hp0 [x] = JB2 E N hp0 x := rfl
    rw [hb, hJf]
    rw [betaSelB_nr E p N hr hZ.ne'] at hA
    unfold betaB at hA
    rwa [numBc_eq hs.2.2.1 (fun θ => hs.2.2.2.1.1 θ none)] at hA

theorem contExp_on_headB {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
    {cc : Experiment Θ × ℕ → Θ → ℝ} {Jf : Hist Θ → Θ → Option A → ℝ} {th0 : Experiment Θ × ℕ → Θ}
    {x : Experiment Θ × ℕ} (hx : x.1 = σE) (θ : Θ) (t : ℕ) :
    (GB E N σE lx cc Jf th0).contExp θ t [x] = PMF.pure [x] := by
  have hoff : ¬ OffHead σE [x] := by
    rintro ⟨x', r, h1, h2⟩
    simp only [List.cons.injEq] at h1; rw [← h1.1] at h2; exact h2 hx
  unfold SenderStrategy.contExp SenderStrategy.contDisc
  rw [addRun_of_stop _ θ t (by
    show nextB E N σE Jf t [x] = _
    unfold nextB; rw [if_neg hoff])]
  rw [PMF.pure_bind]
  have : (disclosed [x] : Finset ℕ → Hist Θ) = fun _ => [x] := by
    funext D; exact disclosed_single' x D
  rw [this]; exact PMF.map_const _ _

/-- the equilibrium payoff is the value of the initial experiment -/
theorem payoff_eqB {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
    {cc : Experiment Θ × ℕ → Θ → ℝ} {Jf : Hist Θ → Θ → Option A → ℝ} {th0 : Experiment Θ × ℕ → Θ} :
    senderPayoff E p (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) =
      ∑' s, probOut E.π0 σE s * E.uBar (postOf E.π0 σE s) := by
  unfold senderPayoff
  set R := recvValue E (αB E p N σE lx cc Jf th0) with hRdef
  have hR : Bdd R := bdd_recvValue E _
  have hRb : ∀ h, |R h| ≤ usBound E := fun h => abs_recvValue_le E _ h
  have hlaw : ∀ θ t, expect ((GB E N σE lx cc Jf th0).recvLaw θ t) R =
      expect (σE θ) (fun s => R [(σE, s)]) := by
    intro θ t
    unfold SenderStrategy.recvLaw
    rw [show (GB E N σE lx cc Jf th0).init = PMF.pure σE from rfl, PMF.pure_bind,
      expect_bind _ _ hR]
    congr 1; funext s
    rw [contExp_on_headB (x := (σE, s)) rfl θ t, expect_pure]
  simp_rw [hlaw]
  simp_rw [tsum_mul_right, pmf_tsum_toReal, one_mul]
  have hsm : ∀ θ, Summable fun s => E.π0 θ * (σE θ s).toReal * R [(σE, s)] :=
    fun θ => ((summable_mul (σE θ) ⟨_, fun s => hRb [(σE, s)]⟩).mul_left (E.π0 θ)).congr
      fun s => by ring
  have hsw : ∑ θ, E.π0 θ * expect (σE θ) (fun s => R [(σE, s)]) =
      ∑' s, ∑ θ, E.π0 θ * (σE θ s).toReal * R [(σE, s)] := by
    rw [Summable.tsum_finsetSum fun θ _ => hsm θ]
    unfold expect
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← tsum_mul_left]
    congr 1; funext s; ring
  rw [hsw]
  congr 1; funext s
  rw [← Finset.sum_mul]
  change probOut E.π0 σE s * _ = _
  by_cases hP : probOut E.π0 σE s = 0
  · rw [hP, zero_mul, zero_mul]
  obtain ⟨θ0, hθ0⟩ : ∃ θ, E.π0 θ * (σE θ s).toReal ≠ 0 := by
    by_contra hc; push Not at hc; exact hP (Finset.sum_eq_zero fun θ _ => hc θ)
  have hθS : θ0 ∈ St [(σE, s)] := mem_St_of_w (x' := (σE, s)) hθ0
  obtain ⟨t, hpt⟩ := exists_pos_type p
  have hne : (recvInfo p [(σE, s)]).Nonempty := by
    have := recv_nonempty_of p hpt (List.cons_ne_nil _ _) (by simp) hθS ∅
    rwa [disclosed_single'] at this
  rw [hRdef, RB_on_head E p N σE lx cc Jf th0 rfl hne, naiveBelief_single]

/-- assembly from the data hypotheses -/
theorem pebe_of_dataB {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
    {cc : Experiment Θ × ℕ → Θ → ℝ} {Jf : Hist Θ → Θ → Option A → ℝ} (th0 : Experiment Θ × ℕ → Θ)
    (H : HypB E p N σE lx cc Jf) (hN : 1 ≤ N) (hp0 : p 0 ≠ 0)
    (hlxA : ∀ x' : Experiment Θ × ℕ, x'.1 ≠ σE → ¬ Revealed [x'] → ∀ a, lx x' a ≠ 0 →
      a ∈ E.Astar (betaSelB E p N x' (cc x') (Jf [x'])))
    (hrecv : ∀ h : Hist Θ, (recvInfo p h).Nonempty → ∀ a, αB E p N σE lx cc Jf th0 h a ≠ 0 →
      a ∈ E.Astar (recvBelief (νB E p N σE lx cc Jf th0) p h))
    (hval : ∑' s, probOut E.π0 σE s * E.uBar (postOf E.π0 σE s) = E.Vbar) :
    IsPEBE E p (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) (νB E p N σE lx cc Jf th0) ∧
      senderPayoff E p (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) = E.Vbar := by
  have hcps := νB_cps E p N σE lx cc Jf th0
  have hind : IsInduced E p (GB E N σE lx cc Jf th0) (νB E p N σE lx cc Jf th0) :=
    genLex_isInduced E p (GB E N σE lx cc Jf th0) (rank revE (rkO E) N)
      (sigB_wf E N σE (v0L E lx) cc Jf th0)
  have hpay : senderPayoff E p (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) = E.Vbar := by
    rw [payoff_eqB]; exact hval
  refine ⟨⟨hcps, hind, hrecv, ?_, ?_, ?_⟩, hpay⟩
  · intro σs'; rw [hpay]; exact payoff_leB H (hk_ofB H hN hp0 hlxA) σs'
  · intro t h hne hS σs'; exact exp_condB H hcps hind t h hne hS σs'
  · intro t hs hS σs'; exact disc_condB H hcps t hs hS σs'

/-- **A PEBE attaining the commitment value** (bounded support with maximal type `N ≥ 1`,
`p(0) > 0`). -/
theorem pebe_bnd (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hp0 : p 0 ≠ 0) (hN : 1 ≤ N) (hpN : p N ≠ 0) (hmax : ∀ t, N < t → p t = 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar := by
  obtain ⟨θ00, -⟩ := E.prior.support_nonempty
  exact ⟨_, _, _, pebe_of_dataB (fun _ => θ00) (hyp_B hA1 hA2 hSC0 hp0 hpN hmax) hN hp0
    (fun x' _ _ a ha => (B2_spec E N hp0 x').2.2.2.2.1 a (lxB2_ne E N hp0 ha))
    (recv_B hA2 hp0 hN hmax _) (σR_value E hA2)⟩

end Main

end Bnd

end SelectiveDisclosure


/-! The recommendation program: when concealment is worth no more than full information in every
state of the support, some optimal joint never conceals. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace LP

open Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)

/-- move the concealment mass of each state to a sender-preferred best reply in that state -/
noncomputable def unconceal (ac : Θ → A) (J : Θ → Option A → ℝ) : Θ → Option A → ℝ :=
  fun θ o => match o with
    | none => 0
    | some a => J θ (some a) + if a = ac θ then J θ none else 0

theorem unconceal_mem {ac : Θ → A} (hac : ∀ θ, ac θ ∈ E.Astar (Pi.single θ 1)) {b : Θ → ℝ}
    {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) : unconceal ac J ∈ jointSet E b := by
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · cases o with
    | none => exact le_refl _
    | some a =>
      simp only [unconceal]
      exact add_nonneg (hJ.1 θ _) (by split_ifs; exact hJ.1 θ none; exact le_refl _)
  · rw [Fintype.sum_option]
    simp only [unconceal, Finset.sum_add_distrib, zero_add]
    rw [Finset.sum_ite_eq' Finset.univ (ac θ), if_pos (Finset.mem_univ _), ← hJ.2.1 θ,
      Fintype.sum_option]
    ring
  · simp only [unconceal, add_mul, Finset.sum_add_distrib]
    refine add_nonneg (hJ.2.2 a a') (Finset.sum_nonneg fun θ _ => ?_)
    split_ifs with h
    · subst h
      have := hac θ a'
      rw [recvPayoff_single, recvPayoff_single] at this
      exact mul_nonneg (hJ.1 θ none) (by linarith)
    · simp

theorem lpObj_unconceal {ac : Θ → A} (hus : ∀ θ, E.us (ac θ) = E.uState θ) (v : ℝ)
    (J : Θ → Option A → ℝ) :
    lpObj E v (unconceal ac J) =
      ∑ θ, ((∑ a, J θ (some a) * E.us a) + J θ none * E.uState θ) := by
  unfold lpObj
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Fintype.sum_option]
  simp only [unconceal, val, zero_mul, zero_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (ac θ) (fun a _ ha => by simp [ha]) (by simp)]
  simp [hus θ]

theorem lpObj_split (v : ℝ) (J : Θ → Option A → ℝ) :
    lpObj E v J = ∑ θ, ((∑ a, J θ (some a) * E.us a) + J θ none * v) := by
  unfold lpObj
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Fintype.sum_option]
  simp only [val]
  ring

/-- **An optimal joint without concealment.** -/
theorem exists_opt_noconceal [Nonempty A] (v : ℝ) {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ)
    (hv : ∀ θ, b θ ≠ 0 → v ≤ E.uState θ) :
    ∃ J ∈ jointSet E b, lpObj E v J = lpVal E v b ∧ ∀ θ, J θ none = 0 := by
  classical
  obtain ⟨J, hJ, hopt⟩ := exists_opt E v hb
  choose ac hac hus using exists_state_act E
  refine ⟨unconceal ac J, unconceal_mem E hac hJ, le_antisymm (le_lpVal E (unconceal_mem E hac hJ)) ?_,
    fun θ => rfl⟩
  rw [← hopt, lpObj_unconceal E hus, lpObj_split]
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases h0 : b θ = 0
  · have : J θ none = 0 := le_antisymm (h0 ▸ jointSet_bound E hJ θ none) (hJ.1 θ none)
    simp [this]
  · have := hv θ h0
    have := hJ.1 θ none
    nlinarith

end LP

end SelectiveDisclosure


/-! Bounded support, `p(0) = 0`: the data (skeptical receiver at heads, no concealment by the
top type at heads) and the hypotheses `HypB`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra MeasureTheory

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]

/-- a joint without concealment is worth at most the concavification -/
theorem lpObj_noconceal_le (E : Environment Θ A) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ)
    {J : Θ → Option A → ℝ} (hJ : J ∈ LP.jointSet E q) (h0 : ∀ θ, J θ none = 0) (v : ℝ) :
    LP.lpObj E v J ≤ E.cavU q := by
  have hJ0 := hJ.1
  have hmass0 : ∀ a, 0 ≤ LP.mass J (some a) := fun a => Finset.sum_nonneg fun θ _ => hJ0 θ _
  set w : A → ℝ := fun a => LP.mass J (some a) with hw
  set μ : A → Θ → ℝ := fun a θ => J θ (some a) / LP.mass J (some a) with hμ
  have hrow : ∀ θ, ∑ a, J θ (some a) = q θ := fun θ => by
    rw [← hJ.2.1 θ, Fintype.sum_option, h0, zero_add]
  have hbar : ∀ θ, ∑ a, w a * μ a θ = q θ := by
    intro θ
    rw [← hrow θ]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hw, hμ]
    by_cases hm : LP.mass J (some a) = 0
    · have : J θ (some a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => hJ0 θ (some a)).1 hm θ (Finset.mem_univ θ)
      rw [hm, this]; simp
    · field_simp
  have hw1 : ∑ a, w a = 1 := by
    simp only [hw, LP.mass]
    rw [Finset.sum_comm]
    simp_rw [hrow]; exact hq.2
  have hμs : ∀ a, w a ≠ 0 → μ a ∈ stdSimplex ℝ Θ := by
    intro a hwa
    have hmp : 0 < LP.mass J (some a) := lt_of_le_of_ne (hmass0 a) (Ne.symm hwa)
    exact ⟨fun θ => div_nonneg (hJ0 θ _) hmp.le, by
      simp only [hμ]
      rw [← Finset.sum_div, show (∑ i, J i (some a)) = LP.mass J (some a) from rfl, div_self hwa]⟩
  refine le_trans ?_ (finmix_le_cavU E w μ hq hmass0 hw1 hμs hbar)
  have hlp : LP.lpObj E v J = ∑ a, LP.mass J (some a) * E.us a := by
    unfold LP.lpObj LP.mass
    simp only [Fintype.sum_option, h0, zero_mul, zero_add, LP.val, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hlp]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hm : LP.mass J (some a) = 0
  · simp [hw, hm]
  have hmp : 0 < LP.mass J (some a) := lt_of_le_of_ne (hmass0 a) (Ne.symm hm)
  exact mul_le_mul_of_nonneg_left (us_le_uBar E (astar_of_obedient E hJ.2.2 hmp)) hmp.le

section Data

variable (E : Environment Θ A) (N : ℕ)

/-- the designated state at a head: the worst consistent state -/
noncomputable def thS (x' : Experiment Θ × ℕ) : Θ :=
  if h : (St [x']).Nonempty then thMin E x' h else E.prior.support_nonempty.some

theorem thS_eq {x' : Experiment Θ × ℕ} (h : (St [x']).Nonempty) : thS E x' = thMin E x' h := by
  unfold thS; rw [dif_pos h]

theorem v0S_le (x' : Experiment Θ × ℕ) (θ : Θ) (hθ : naiveBelief E [x'] θ ≠ 0) :
    v0L E (lS E) x' ≤ E.uState θ := by
  have hS : θ ∈ St [x'] := mem_St_of_naiveBelief E hθ
  have hne : (St [x']).Nonempty := ⟨θ, hS⟩
  rw [v0L_lS E hne]
  exact (thMin_spec E x' hne).2 θ hS

/-- the top type's recommendation joint at a head: optimal and never concealing -/
noncomputable def JS0 (x' : Experiment Θ × ℕ) : Θ → Option A → ℝ :=
  Classical.choose (LP.exists_opt_noconceal E (v0L E (lS E) x') (naiveBelief_nonneg_gen E [x'])
    (v0S_le E x'))

theorem JS0_spec (x' : Experiment Θ × ℕ) :
    JS0 E x' ∈ LP.jointSet E (naiveBelief E [x']) ∧
      LP.lpObj E (v0L E (lS E) x') (JS0 E x') = LP.lpVal E (v0L E (lS E) x') (naiveBelief E [x']) ∧
      ∀ θ, JS0 E x' θ none = 0 := by
  have := Classical.choose_spec (LP.exists_opt_noconceal E (v0L E (lS E) x')
    (naiveBelief_nonneg_gen E [x']) (v0S_le E x'))
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- the recommendation joints -/
noncomputable def JfS : Hist Θ → Θ → Option A → ℝ
  | [] => fun _ _ => 0
  | [x'] => JS0 E x'
  | x' :: y :: g => Classical.choose (LP.exists_opt E (v0L E (lS E) x')
      (naiveBelief_nonneg_gen E (x' :: y :: g)))

theorem JfS_opt (x' : Experiment Θ × ℕ) (g : Hist Θ) :
    JfS E (x' :: g) ∈ LP.jointSet E (naiveBelief E (x' :: g)) ∧
      LP.lpObj E (v0L E (lS E) x') (JfS E (x' :: g)) =
        LP.lpVal E (v0L E (lS E) x') (naiveBelief E (x' :: g)) := by
  cases g with
  | nil => exact ⟨(JS0_spec E x').1, (JS0_spec E x').2.1⟩
  | cons y g =>
    simp only [JfS]
    exact Classical.choose_spec (LP.exists_opt E (v0L E (lS E) x')
      (naiveBelief_nonneg_gen E (x' :: y :: g)))

end Data

section Hyp

variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σstar : ProbabilityMeasure (Belief Θ)}

theorem hyp_B0 (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hpN : p N ≠ 0) (hmax : ∀ t, N < t → p t = 0) :
    HypB E p N (σR E hA2) (lS E) (cS E) (JfS E) where
  hA1 := hA1
  hpN := hpN
  hmax := hmax
  hc := fun x' θ => by unfold cS; split_ifs <;> norm_num
  hfp1 := fun x' θ hx h => by unfold cS; rw [if_pos (Or.inl h)]
  hfp0 := fun x' θ hx h => by
    unfold cS
    rw [if_neg]
    rintro (hl | ⟨h', rfl⟩)
    · exact lt_asymm h hl
    · rw [v0L_lS E h'] at h; exact lt_irrefl _ h
  hJopt := fun x' hx g hS => JfS_opt E x' g
  hSC := fun x hx hS => by
    rw [naiveBelief_single, hx]
    exact σR_credible E hA2 hSC0 x.2
  hv0rev := fun x' θ hx hθ => by
    have h : (St [x']).Nonempty := ⟨θ, by rw [hθ]; simp⟩
    rw [v0L_lS E h]
    have := (thMin_spec E x' h).1
    rw [hθ, Finset.mem_singleton] at this
    rw [this]

end Hyp

end Bnd

end SelectiveDisclosure


/-! Bounded support, `p(0) = 0`: receiver optimality, the ex-ante bound and the PEBE. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false


namespace SelectiveDisclosure

namespace Bnd

open Play InfraR Unb Infra MeasureTheory

variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]

section Belief

variable (E : Environment Θ A)

theorem naiveBelief_pos_of {x' : Experiment Θ × ℕ} {θ : Θ} (hθ : θ ∈ St [x']) :
    0 < naiveBelief E [x'] θ :=
  div_pos (naiveLik_pos E hθ) (sum_naiveLik_pos E ⟨θ, hθ⟩)

theorem naiveBelief_zero_of {x' : Experiment Θ × ℕ} {θ : Θ} (hθ : θ ∉ St [x']) :
    naiveBelief E [x'] θ = 0 := by
  show naiveLik E [x'] θ / _ = 0
  rw [naiveLik_zero E hθ, zero_div]

theorem numB_S {x' : Experiment Θ × ℕ} (hS : (St [x']).Nonempty) (pm pN : ℝ)
    {J : Θ → Option A → ℝ} (hJ0 : ∀ θ, J θ none = 0) :
    numB 0 pm pN (naiveBelief E [x']) (cS E x') J =
      fun θ => if θ = thMin E x' hS then pm * naiveBelief E [x'] θ else 0 := by
  funext θ
  unfold numB
  rw [hJ0]
  split_ifs with h
  · subst h; rw [cS_thMin]; ring
  · by_cases hθS : θ ∈ St [x']
    · rw [cS_zero E hS hθS h]; ring
    · rw [naiveBelief_zero_of E hθS]; ring

theorem betaS_eq {x' : Experiment Θ × ℕ} (hS : (St [x']).Nonempty) {pm pN : ℝ} (hpm : 0 < pm)
    {J : Θ → Option A → ℝ} (hJ0 : ∀ θ, J θ none = 0) :
    (fun θ => numB 0 pm pN (naiveBelief E [x']) (cS E x') J θ /
        ∑ θ', numB 0 pm pN (naiveBelief E [x']) (cS E x') J θ') = Pi.single (thMin E x' hS) 1 ∧
      0 < ∑ θ', numB 0 pm pN (naiveBelief E [x']) (cS E x') J θ' := by
  rw [numB_S E hS pm pN hJ0]
  rw [Finset.sum_ite_eq' Finset.univ (thMin E x' hS), if_pos (Finset.mem_univ _)]
  have hpos : 0 < pm * naiveBelief E [x'] (thMin E x' hS) :=
    mul_pos hpm (naiveBelief_pos_of E (thMin_spec E x' hS).1)
  refine ⟨?_, hpos⟩
  funext θ
  by_cases h : θ = thMin E x' hS
  · subst h; simp only [if_true, Pi.single_eq_same]; exact div_self hpos.ne'
  · simp only [if_neg h, Pi.single_eq_of_ne h, zero_div]

end Belief

section Main

variable {E : Environment Θ A} {p : PMF ℕ} {N : ℕ} {σstar : ProbabilityMeasure (Belief Θ)}

theorem single_type_of (hp0 : p 0 = 0) (hpm : (prevMass p N).toReal = 0) :
    ∀ t, t ≠ N → p t = 0 := by
  have hpm' : prevMass p N = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hpm with h | h
    · exact h
    · exact absurd h (ne_top_of_le_ne_top ENNReal.one_ne_top (prevMass_le_one N p))
  intro t ht
  by_cases h0 : t = 0
  · rw [h0]; exact hp0
  have := ENNReal.tsum_eq_zero.1 hpm' t
  simpa [h0, ht] using this

theorem lS_single {x' : Experiment Θ × ℕ} (hS : (St [x']).Nonempty) :
    lS E x' = PMF.pure (bestU E (Pi.single (thMin E x' hS) 1)) := by
  simp [lS, dif_pos hS]

/-- the receiver condition -/
theorem recv_B0 (hA2 : E.IsUniqueOptimal σstar) (hp0 : p 0 = 0) (hN : 1 ≤ N) (hpN : p N ≠ 0)
    (hmax : ∀ t, N < t → p t = 0) (h : Hist Θ)
    (hne : (recvInfo p h).Nonempty) (a : A)
    (ha : αB E p N (σR E hA2) (lS E) (cS E) (JfS E) (thS E) h a ≠ 0) :
    a ∈ E.Astar (recvBelief (νB E p N (σR E hA2) (lS E) (cS E) (JfS E) (thS E)) p h) := by
  refine alphaB_opt E N (σR E hA2) (lS E) _ h ?_ a ha
  rintro x rfl hx a' ha'
  have hsupp := suppIn_recvB E p N (σR E hA2) (lS E) (cS E) (JfS E) (thS E) hne
  have hS := St_nonempty_of_suppIn hsupp
  rw [lS_single hS] at ha'
  rw [pure_ne ha']
  suffices hμ : recvBelief (νB E p N (σR E hA2) (lS E) (cS E) (JfS E) (thS E)) p [x] =
      Pi.single (thMin E x hS) 1 by
    rw [hμ]; exact bestU_mem E _
  have hJ := (JS0_spec E x).1
  have hJ0 := (JS0_spec E x).2.2
  by_cases hr : Revealed [x]
  · obtain ⟨θ, hθ⟩ := hr
    have hμ := simplex_single (hθ ▸ hsupp)
    have ht := (thMin_spec E x hS).1
    rw [hθ, Finset.mem_singleton] at ht
    rw [hμ, ht]
  have hc : ∀ θ, 0 ≤ cS E x θ ∧ cS E x θ ≤ 1 := fun θ => by unfold cS; split_ifs <;> norm_num
  by_cases hpm : (prevMass p N).toReal = 0
  · have hpt := single_type_of hp0 hpm
    funext θ
    rw [recvBelief_head_desB E N (σR E hA2) (v0L E (lS E)) (cS E) (JfS E) (thS E) hx hr hN hpt
      (fun θ hθ => (thMin_spec E x hS).2 θ (mem_St.2 (by simpa using hθ)) |>.trans_eq' (v0L_lS E hS).symm)
      (fun θ hθ => by
        have hθS : θ ∈ St [x] := mem_St.2 (by simpa using hθ)
        show ejE (JS0 E x) (naiveBelief E [x]) θ (ocode Θ (none : Option A)) = 0
        rw [ejE_apply_ocode (naiveBelief_pos_of E hθS) (hJ.1 θ) (hJ.2.1 θ), hJ0 θ, zero_div,
          ENNReal.ofReal_zero])
      hpN (by rw [v0L_lS E hS, thS_eq E hS])
      (by rw [thS_eq E hS]; exact mem_St.1 (thMin_spec E x hS).1 x (by simp)) θ,
      thS_eq E hS, Pi.single_apply]
  · have hpm' : 0 < (prevMass p N).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpm)
    obtain ⟨hβ, hpos⟩ := betaS_eq E hS (pN := (p N).toReal) hpm' hJ0
    have hZ := sum_naiveLik_pos E hS
    have hp00 : (p 0).toReal = 0 := by rw [hp0]; rfl
    funext θ
    have := recvBelief_headB_real E N (σR E hA2) (v0L E (lS E)) (cS E) (JfS E) (thS E) hx hr p hN
      hmax hc hJ hZ (by rw [hp00]; exact hpos) θ
    rw [this, hp00]
    exact congrFun hβ θ

/-- the per-head split bound -/
theorem hk_B0 (hA2 : E.IsUniqueOptimal σstar)
    (H : HypB E p N (σR E hA2) (lS E) (cS E) (JfS E)) (hN : 1 ≤ N) (hp0 : p 0 = 0)
    (x' : Experiment Θ × ℕ) (hm : probOut E.π0 x'.1 x'.2 ≠ 0) :
    ∑ t ∈ Finset.range (N + 1), (p t).toReal * kB E N (σR E hA2) (lS E) t x' ≤
      E.cavU (postOf E.π0 x'.1 x'.2) := by
  have hπ := prior_simplex E
  have hq := postOf_simplex hπ hm
  set q := postOf E.π0 x'.1 x'.2 with hqdef
  by_cases hx : x'.1 = σR E hA2
  · have : ∀ t, kB E N (σR E hA2) (lS E) t x' = E.uBar q := fun t => by unfold kB; rw [if_pos hx]
    simp only [this]
    rw [← Finset.sum_mul, psum_range H, one_mul]
    exact uBar_le_cavU E hq
  rw [sum_kB_off H hN hx]
  have hp00 : (p 0).toReal = 0 := by rw [hp0]; rfl
  have hpm' : 0 ≤ (prevMass p N).toReal := ENNReal.toReal_nonneg
  have hpN' : 0 ≤ (p N).toReal := ENNReal.toReal_nonneg
  have h1 := p_triple H hN
  have hS : (St [x']).Nonempty := by
    obtain ⟨θ0, hθ0⟩ : ∃ θ, q θ ≠ 0 := by
      by_contra hc; push Not at hc; have := hq.2; simp [hc] at this
    exact ⟨θ0, mem_St_of_w (by rw [postOf_mul hm]; exact mul_ne_zero hm hθ0)⟩
  by_cases hr : Revealed [x']
  · obtain ⟨θr, hθr⟩ := hr
    have hqs : q = Pi.single θr 1 := by
      rw [hqdef, ← naiveBelief_single]; exact naiveBelief_single_of E hθr
    have hv := H.hv0rev x' θr hx hθr
    rw [← hqdef, hqs, hv]
    have hmid : ∑ θ, (Pi.single θr 1 : Θ → ℝ) θ * max (E.uState θ) (E.uState θr) = E.uState θr := by
      rw [Finset.sum_eq_single θr (fun θ _ hθ => by simp [hθ]) (by simp)]
      simp
    rw [hmid]
    have hN' := LP.lpVal_single_le E (E.uState θr) θr
    rw [max_self] at hN'
    have hc := uBar_le_cavU E (μ := Pi.single θr 1) (hqs ▸ hq)
    calc (p 0).toReal * E.uState θr + (prevMass p N).toReal * E.uState θr +
          (p N).toReal * LP.lpVal E (E.uState θr) (Pi.single θr 1)
        ≤ (p 0).toReal * E.uState θr + (prevMass p N).toReal * E.uState θr +
          (p N).toReal * E.uState θr := by gcongr
      _ = E.uState θr := by rw [← add_mul, ← add_mul, h1, one_mul]
      _ ≤ _ := hc
  -- non-revealed head
  have hqn : q = naiveBelief E [x'] := (naiveBelief_single E x').symm
  obtain ⟨hJ, hJo⟩ := H.hJopt x' hx [] hS
  have hJ0 : ∀ θ, JfS E [x'] θ none = 0 := (JS0_spec E x').2.2
  rw [← hqdef, hqn, ← hJo, hp00]
  have hqs : naiveBelief E [x'] ∈ stdSimplex ℝ Θ := hqn ▸ hq
  by_cases hpm : (prevMass p N).toReal = 0
  · rw [hpm] at h1 ⊢
    have hpN1 : (p N).toReal = 1 := by linarith
    rw [hpN1]
    simp only [zero_mul, zero_add, one_mul]
    exact lpObj_noconceal_le E hqs hJ hJ0 _
  · have hpm' : 0 < (prevMass p N).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpm)
    obtain ⟨hβ, hpos⟩ := betaS_eq E hS (pN := (p N).toReal) hpm' hJ0
    have hv : v0L E (lS E) x' = ∑ a, (lS E x' a).toReal * E.us a := rfl
    rw [hv]
    refine split_le E hqs le_rfl hpm'.le hpN' (by rw [← hp00]; exact h1) (H.hc x') hJ
      (fun a => ENNReal.toReal_nonneg)
      (by have := pmf_tsum_toReal (lS E x'); rwa [tsum_fintype] at this) hpos ?_
      (fun θ h => H.hfp1 x' θ hx (by rw [hv]; exact h))
      (fun θ h => H.hfp0 x' θ hx (by rw [hv]; exact h))
    intro a ha
    have ha' : lS E x' a ≠ 0 := fun h => ha (by simp [h])
    rw [lS_single hS] at ha'
    rw [hβ, pure_ne ha']
    exact bestU_mem E _

/-- assembly from the data hypotheses, given the per-head split bound -/
theorem pebe_of_dataB' {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
    {cc : Experiment Θ × ℕ → Θ → ℝ} {Jf : Hist Θ → Θ → Option A → ℝ} (th0 : Experiment Θ × ℕ → Θ)
    (H : HypB E p N σE lx cc Jf)
    (hk : ∀ x' : Experiment Θ × ℕ, probOut E.π0 x'.1 x'.2 ≠ 0 →
      ∑ t ∈ Finset.range (N + 1), (p t).toReal * kB E N σE lx t x' ≤
        E.cavU (postOf E.π0 x'.1 x'.2))
    (hrecv : ∀ h : Hist Θ, (recvInfo p h).Nonempty → ∀ a, αB E p N σE lx cc Jf th0 h a ≠ 0 →
      a ∈ E.Astar (recvBelief (νB E p N σE lx cc Jf th0) p h))
    (hval : ∑' s, probOut E.π0 σE s * E.uBar (postOf E.π0 σE s) = E.Vbar) :
    IsPEBE E p (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) (νB E p N σE lx cc Jf th0) ∧
      senderPayoff E p (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) = E.Vbar := by
  have hcps := νB_cps E p N σE lx cc Jf th0
  have hind : IsInduced E p (GB E N σE lx cc Jf th0) (νB E p N σE lx cc Jf th0) :=
    genLex_isInduced E p (GB E N σE lx cc Jf th0) (rank revE (rkO E) N)
      (sigB_wf E N σE (v0L E lx) cc Jf th0)
  have hpay : senderPayoff E p (GB E N σE lx cc Jf th0) (αB E p N σE lx cc Jf th0) = E.Vbar := by
    rw [payoff_eqB]; exact hval
  refine ⟨⟨hcps, hind, hrecv, ?_, ?_, ?_⟩, hpay⟩
  · intro σs'; rw [hpay]; exact payoff_leB H hk σs'
  · intro t h hne hS σs'; exact exp_condB H hcps hind t h hne hS σs'
  · intro t hs hS σs'; exact disc_condB H hcps t hs hS σs'

/-- **A PEBE attaining the commitment value** (bounded support with maximal type `N ≥ 1`,
`p(0) = 0`). -/
theorem pebe_bnd0 (hA1 : E.Assumption1) (hA2 : E.IsUniqueOptimal σstar)
    (hSC0 : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (hp0 : p 0 = 0) (hN : 1 ≤ N) (hpN : p N ≠ 0) (hmax : ∀ t, N < t → p t = 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar :=
  ⟨_, _, _, pebe_of_dataB' (thS E) (hyp_B0 hA1 hA2 hSC0 hpN hmax)
    (hk_B0 hA2 (hyp_B0 hA1 hA2 hSC0 hpN hmax) hN hp0)
    (recv_B0 hA2 hp0 hN hpN hmax) (σR_value E hA2)⟩

end Main

end Bnd

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : MeasureTheory.ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (hSC : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (p : PMF ℕ) (N : ℕ) (hN : 1 ≤ N) (hpN : p N ≠ 0) (hmax : ∀ t, N < t → p t = 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar := by
  classical
  by_cases hp0 : p 0 = 0
  · exact SelectiveDisclosure.Bnd.pebe_bnd0 hA1 hA2 hSC hp0 hN hpN hmax
  · exact SelectiveDisclosure.Bnd.pebe_bnd hA1 hA2 hSC hp0 hN hpN hmax
