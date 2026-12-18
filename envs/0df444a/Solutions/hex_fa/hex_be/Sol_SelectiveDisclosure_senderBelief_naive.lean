-- Prove2me | solution 1 for SelectiveDisclosure.senderBelief_naive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:47:46.7069+00:00
-- url     : https://prove2.me/submissions/417ec188-fb01-4645-a99c-c37f1e1dce57

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief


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

open MeasureTheory SelectiveDisclosure SelectiveDisclosure.Infra in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) (ν : ConditionalLaw (Play Θ))
    (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (hSI : (Play.senderInfo p t h).Nonempty) (θ : Θ) :
    senderBelief ν p t h θ = naiveBelief E h θ :=
  Infra.senderBelief_naive hν hind t h hne hSI θ
