-- Prove2me | solution 1 for InflMaxAdapt.edgeDP_le_edgeAdaptive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:47.767992+00:00
-- url     : https://prove2.me/submissions/ba0e45f3-3474-44ec-a8bf-59700f18d58a

import Mathlib
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
import Definitions.hex_80.hex_13.Def_InflMaxAdapt_Adaptive
import Definitions.hex_0f.hex_4c.Def_InflMaxAdapt_edgeAdaptive
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
import Definitions.hex_62.hex_ff.Def_InflMaxAdapt_Policy_run
import Definitions.hex_10.hex_c8.Def_InflMaxAdapt_Policy_seeds
import Definitions.hex_7a.hex_e8.Def_InflMaxAdapt_Policy_IsMeasurable

namespace IMA_A3
open InflMaxAdapt FinBern

set_option linter.unusedSectionVars false

section Generic
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The greedy run with the "new activations" map `N` and choice function `g`. -/
def grn (N : Finset ι → Finset V → V → Finset V) (g : ℕ → Finset V → V) :
    ℕ → Finset V → Finset ι → Finset V
  | 0, W, _ => W
  | m + 1, W, A => grn N g m (W ∪ N A W (g m W)) A

theorem inter_sub {A A' P Q : Finset ι} (h : A ∩ P = A' ∩ P) (hQ : Q ⊆ P) :
    A ∩ Q = A' ∩ Q := by
  ext x
  have := Finset.ext_iff.mp h x
  simp only [Finset.mem_inter] at this ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(this.mp ⟨h1, hQ h2⟩).1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(this.mpr ⟨h1, hQ h2⟩).1, h2⟩

theorem grn_loc (N : Finset ι → Finset V → V → Finset V) (D : Finset V → Finset ι)
    (g : ℕ → Finset V → V)
    (hloc : ∀ A A' W v, A ∩ D W = A' ∩ D W → N A W v = N A' W v)
    (hanti : ∀ W W', W ⊆ W' → D W' ⊆ D W) :
    ∀ m W A A', A ∩ D W = A' ∩ D W → grn N g m W A = grn N g m W A'
  | 0 => by intros; rfl
  | m + 1 => by
    intro W A A' h
    simp only [grn]
    rw [hloc A A' W _ h]
    exact grn_loc N D g hloc hanti m _ A A'
      (inter_sub h (hanti _ _ Finset.subset_union_left))

theorem grn_value (r : ι → ℝ) (N : Finset ι → Finset V → V → Finset V) (D : Finset V → Finset ι)
    (g : ℕ → Finset V → V) (DP : ℕ → Finset V → ℝ)
    (hDP0 : ∀ W, DP 0 W = W.card)
    (hDP : ∀ m W, DP (m + 1) W = ∑ A, pw r A * DP m (W ∪ N A W (g m W)))
    (hloc : ∀ A A' W v, A ∩ D W = A' ∩ D W → N A W v = N A' W v)
    (hanti : ∀ W W', W ⊆ W' → D W' ⊆ D W)
    (hstop : ∀ A A' W v, A ∩ (D W \ D (W ∪ N A W v)) = A' ∩ (D W \ D (W ∪ N A W v)) →
      N A' W v = N A W v) :
    ∀ m W, ∑ A, pw r A * ((grn N g m W A).card : ℝ) = DP m W
  | 0, W => by simp only [grn, hDP0, ← Finset.sum_mul, sum_pw, one_mul]
  | m + 1, W => by
    set v := g m W
    let S : Finset ι → Finset ι := fun A => D W \ D (W ∪ N A W v)
    let F : Finset ι → Finset ι → ℝ := fun A X => ((grn N g m (W ∪ N A W v) X).card : ℝ)
    have hS : IsStopping S := by
      intro A A' h
      simp only [S]
      rw [hstop A A' W v h]
    have h1 : ∀ A A' X, A ∩ S A = A' ∩ S A → F A' X = F A X := by
      intro A A' X h
      simp only [F]
      rw [hstop A A' W v h]
    have h2 : ∀ A X X', X \ S A = X' \ S A → F A X = F A X' := by
      intro A X X' h
      simp only [F]
      rw [grn_loc N D g hloc hanti m _ X X' ?_]
      ext x
      constructor
      · intro hx
        rw [Finset.mem_inter] at hx ⊢
        refine ⟨?_, hx.2⟩
        have hxS : x ∉ S A := by
          simp only [S, Finset.mem_sdiff, not_and, not_not]; intro _; exact hx.2
        have : x ∈ X \ S A := Finset.mem_sdiff.mpr ⟨hx.1, hxS⟩
        rw [h] at this
        exact (Finset.mem_sdiff.mp this).1
      · intro hx
        rw [Finset.mem_inter] at hx ⊢
        refine ⟨?_, hx.2⟩
        have hxS : x ∉ S A := by
          simp only [S, Finset.mem_sdiff, not_and, not_not]; intro _; exact hx.2
        have : x ∈ X' \ S A := Finset.mem_sdiff.mpr ⟨hx.1, hxS⟩
        rw [← h] at this
        exact (Finset.mem_sdiff.mp this).1
    have key := resample (r := r) hS F h1 h2
    have e1 : ∑ A, pw r A * ((grn N g (m + 1) W A).card : ℝ) = ∑ A, pw r A * F A A := rfl
    rw [e1, key, hDP]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1
    exact grn_value r N D g DP hDP0 hDP hloc hanti hstop m _

/-- The forward states of the greedy policy with budget `k`. -/
def fst (N : Finset ι → Finset V → V → Finset V) (g : ℕ → Finset V → V) (k : ℕ)
    (A : Finset ι) : ℕ → Finset V
  | 0 => ∅
  | i + 1 => fst N g k A i ∪ N A (fst N g k A i) (g (k - 1 - i) (fst N g k A i))

theorem grn_fst (N : Finset ι → Finset V → V → Finset V) (g : ℕ → Finset V → V) (k : ℕ)
    (A : Finset ι) : ∀ j, j ≤ k → grn N g j (fst N g k A (k - j)) A = fst N g k A k
  | 0, _ => by simp [grn]
  | j + 1, hj => by
    obtain ⟨i, rfl⟩ : ∃ i, k = i + j + 1 := ⟨k - j - 1, by omega⟩
    have e1 : i + j + 1 - (j + 1) = i := by omega
    have e2 : i + j + 1 - j = i + 1 := by omega
    have e3 : i + j + 1 - 1 - i = j := by omega
    rw [e1, grn]
    have := grn_fst N g (i + j + 1) A j (by omega)
    rw [e2, fst, e3] at this
    exact this

/-- The greedy policy on `Ω = Unit`. -/
def gpol (g : ℕ → Finset V → V) (k : ℕ) : Policy V k Unit where
  rule i _ h := g (k - 1 - i.val) (Finset.univ.biUnion h)

theorem gpol_casc (N : Finset ι → Finset V → V → Finset V) (g : ℕ → Finset V → V) (k : ℕ)
    (casc : Finset ι → Finset V → Finset V)
    (c1 : ∀ A S w, w ∈ casc A S ↔ ∃ s ∈ S, w ∈ casc A {s})
    (hstep : ∀ A S v, casc A {v} ∪ casc A S = casc A S ∪ N A (casc A S) v)
    (A : Finset ι) :
    casc A ((gpol g k).seeds () (fun v => casc A {v})) = grn N g k ∅ A := by
  set run := (gpol g k).run () (fun v => casc A {v})
  -- prefix seed sets
  let P : ℕ → Finset V := fun i => (Finset.univ.filter fun j : Fin k => j.val < i).image run
  have hU : ∀ i : Fin k, Finset.univ.biUnion
      (fun j : Fin i.val => casc A {run ⟨j.val, lt_trans j.isLt i.isLt⟩}) = casc A (P i.val) := by
    intro i
    ext w
    rw [c1]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨_, ⟨⟨j.val, lt_trans j.isLt i.isLt⟩, j.isLt, rfl⟩, hj⟩
    · rintro ⟨s, ⟨j, hj, rfl⟩, hw⟩; exact ⟨⟨j.val, hj⟩, hw⟩
  have hrun : ∀ i : Fin k, run i = g (k - 1 - i.val) (casc A (P i.val)) := by
    intro i
    have := Policy.run_eq (gpol g k) () (fun v => casc A {v}) i
    rw [← hU i]; exact this
  have hst : ∀ i, i ≤ k → casc A (P i) = fst N g k A i := by
    intro i
    induction i with
    | zero =>
      intro _
      ext w; rw [c1]; simp [P, fst]
    | succ i ih =>
      intro hi
      have hPi : P (i + 1) = insert (run ⟨i, by omega⟩) (P i) := by
        ext w
        simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
          · exact Or.inr ⟨j, h, rfl⟩
          · left; congr 1; exact Fin.ext h
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨_, by simp, rfl⟩
          · exact ⟨j, by omega, rfl⟩
      have hins : casc A (P (i + 1)) = casc A {run ⟨i, by omega⟩} ∪ casc A (P i) := by
        rw [hPi]
        ext w
        rw [Finset.mem_union, c1, c1 A (P i), c1 A {_}]
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨s, rfl | hs, hw⟩
          · left; exact hw
          · right; exact ⟨s, hs, hw⟩
        · rintro (hw | ⟨s, hs, hw⟩)
          · exact ⟨_, Or.inl rfl, hw⟩
          · exact ⟨s, Or.inr hs, hw⟩
      rw [hins, hstep, ih (by omega), fst, hrun]
      simp only
      rw [ih (by omega)]
  have hall : (gpol g k).seeds () (fun v => casc A {v}) = P k := by
    ext w; simp [Policy.seeds, P, run]
  rw [hall, hst k le_rfl]
  have := grn_fst N g k A k le_rfl
  simp only [Nat.sub_self] at this
  rw [← this]
  rfl

/-- Relation lemmas. -/
theorem rtg_agree {R R' : V → V → Prop} {v : V}
    (h : ∀ x, Relation.ReflTransGen R v x → ∀ y, (R x y ↔ R' x y)) (w : V) :
    Relation.ReflTransGen R' v w ↔ Relation.ReflTransGen R v w := by
  constructor
  · intro hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact ih.tail ((h _ ih _).mpr hxy)
  · intro hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail hvx hxy ih => exact ih.tail ((h _ hvx _).mp hxy)

theorem rtg_split {R : V → V → Prop} {W : Finset V}
    (hcl : ∀ x y, R x y → x ∈ W → y ∈ W) {v w : V} (hv : v ∉ W)
    (hw : Relation.ReflTransGen R v w) :
    w ∈ W ∨ (Relation.ReflTransGen (fun x y => R x y ∧ x ∉ W ∧ y ∉ W) v w ∧ w ∉ W) := by
  induction hw with
  | refl => exact Or.inr ⟨Relation.ReflTransGen.refl, hv⟩
  | @tail x y _ hxy ih =>
    rcases ih with hx | ⟨hx, hxW⟩
    · exact Or.inl (hcl _ _ hxy hx)
    · by_cases hy : y ∈ W
      · exact Or.inl hy
      · exact Or.inr ⟨hx.tail ⟨hxy, hxW, hy⟩, hy⟩

theorem rtg_mono {R R' : V → V → Prop} (h : ∀ x y, R x y → R' x y) {v w : V}
    (hw : Relation.ReflTransGen R v w) : Relation.ReflTransGen R' v w := by
  induction hw with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

theorem rtg_out {R : V → V → Prop} {W : Finset V} {v w : V} (hv : v ∉ W)
    (hw : Relation.ReflTransGen (fun x y => R x y ∧ x ∉ W ∧ y ∉ W) v w) : w ∉ W := by
  induction hw with
  | refl => exact hv
  | tail _ hxy _ => exact hxy.2.2

theorem rtg_congr {R R' : V → V → Prop} (h : ∀ x y, R x y ↔ R' x y) {v w : V} :
    Relation.ReflTransGen R v w ↔ Relation.ReflTransGen R' v w := by
  have : R = R' := funext₂ fun x y => propext (h x y)
  subst this; rfl

theorem rtg_stay {R : V → V → Prop} {W : Finset V}
    (hcl : ∀ x y, R x y → x ∈ W → y ∈ W) {v w : V} (hv : v ∈ W)
    (hw : Relation.ReflTransGen R v w) : w ∈ W := by
  induction hw with
  | refl => exact hv
  | tail _ hxy ih => exact hcl _ _ hxy ih

theorem value_le_card {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (w : Finset ι → ℝ) (hw0 : ∀ A, 0 ≤ w A)
    (hw1 : ∑ A, w A = 1) (f : Ω → Finset ι → Finset V) :
    ∫ ω, ∑ A, w A * ((f ω A).card : ℝ) ∂μ ≤ (Fintype.card V : ℝ) := by
  have hpt : ∀ ω, ∑ A, w A * ((f ω A).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    intro ω
    calc ∑ A, w A * ((f ω A).card : ℝ) ≤ ∑ A, w A * (Fintype.card V : ℝ) := by
          refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (hw0 A)
          exact_mod_cast Finset.card_le_univ _
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  by_cases hint : MeasureTheory.Integrable (fun ω => ∑ A, w A * ((f ω A).card : ℝ)) μ
  · calc _ ≤ ∫ _ω, (Fintype.card V : ℝ) ∂μ :=
          MeasureTheory.integral_mono hint (MeasureTheory.integrable_const _) hpt
      _ = _ := by simp
  · rw [MeasureTheory.integral_undef hint]; positivity

theorem value_nonneg {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (w : Finset ι → ℝ) (hw0 : ∀ A, 0 ≤ w A) (f : Ω → Finset ι → Finset V) :
    0 ≤ ∫ ω, ∑ A, w A * ((f ω A).card : ℝ) ∂μ :=
  MeasureTheory.integral_nonneg fun ω =>
    Finset.sum_nonneg fun A _ => mul_nonneg (hw0 A) (by positivity)

theorem gpol_meas (g : ℕ → Finset V → V) (k : ℕ) : (gpol g k).IsMeasurable := by
  intro i h v
  exact MeasurableSet.of_discrete

end Generic

section Arc
variable {V : Type} [Fintype V] [DecidableEq V]

def arcD (W : Finset V) : Finset (V × V) := Finset.univ.filter fun a => a.1 ∉ W ∧ a.2 ∉ W

theorem mem_arcCascade (A : Finset (V × V)) (S : Finset V) (w : V) :
    w ∈ arcCascade A S ↔ ∃ s ∈ S, Relation.ReflTransGen (fun x y => (x, y) ∈ A) s w := by
  unfold arcCascade; simp

theorem mem_arcNew (A : Finset (V × V)) (W : Finset V) {v : V} (hv : v ∉ W) (w : V) :
    w ∈ arcNew A W v ↔
      Relation.ReflTransGen (fun x y => (x, y) ∈ A ∧ x ∉ W ∧ y ∉ W) v w := by
  unfold arcNew; rw [if_neg hv, mem_arcCascade]; simp [Finset.mem_filter]

theorem arc_c1 (A : Finset (V × V)) (S : Finset V) (w : V) :
    w ∈ arcCascade A S ↔ ∃ s ∈ S, w ∈ arcCascade A {s} := by
  simp [mem_arcCascade]

theorem arc_hloc (A A' : Finset (V × V)) (W : Finset V) (v : V)
    (h : A ∩ arcD W = A' ∩ arcD W) : arcNew A W v = arcNew A' W v := by
  unfold arcNew
  have : A.filter (fun a => a.1 ∉ W ∧ a.2 ∉ W) = A'.filter (fun a => a.1 ∉ W ∧ a.2 ∉ W) := by
    ext a
    have := Finset.ext_iff.mp h a
    simp only [arcD, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
    tauto
  rw [this]

theorem arc_hanti (W W' : Finset V) (h : W ⊆ W') : arcD W' ⊆ arcD W := by
  intro a ha
  simp only [arcD, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ⟨fun h' => ha.1 (h h'), fun h' => ha.2 (h h')⟩

theorem arc_hstop (A A' : Finset (V × V)) (W : Finset V) (v : V)
    (h : A ∩ (arcD W \ arcD (W ∪ arcNew A W v)) = A' ∩ (arcD W \ arcD (W ∪ arcNew A W v))) :
    arcNew A' W v = arcNew A W v := by
  by_cases hv : v ∈ W
  · simp [arcNew, hv]
  ext w
  rw [mem_arcNew _ _ hv, mem_arcNew _ _ hv]
  apply rtg_agree
  intro x hx y
  have hxW : x ∉ W := rtg_out hv hx
  have hxN : x ∈ arcNew A W v := (mem_arcNew _ _ hv x).2 hx
  by_cases hy : y ∈ W
  · simp [hy]
  have := Finset.ext_iff.mp h (x, y)
  simp [arcD, hxW, hy, hxN] at this
  simp [hxW, hy, this]

theorem arc_hstep (A : Finset (V × V)) (S : Finset V) (v : V) :
    arcCascade A {v} ∪ arcCascade A S = arcCascade A S ∪ arcNew A (arcCascade A S) v := by
  set W := arcCascade A S with hWdef
  have hcl : ∀ x y, (x, y) ∈ A → x ∈ W → y ∈ W := by
    intro x y hxy hx
    rw [hWdef, mem_arcCascade] at hx ⊢
    obtain ⟨s, hs, h⟩ := hx; exact ⟨s, hs, h.tail hxy⟩
  have hv1 : ∀ w, w ∈ arcCascade A {v} ↔ Relation.ReflTransGen (fun x y => (x, y) ∈ A) v w := by
    intro w; rw [mem_arcCascade]; simp
  ext w
  simp only [Finset.mem_union, hv1]
  by_cases hv : v ∈ W
  · simp only [arcNew, if_pos hv, Finset.notMem_empty, or_false]
    constructor
    · rintro (h | h)
      · exact rtg_stay (R := fun x y => (x, y) ∈ A) hcl hv h
      · exact h
    · exact Or.inr
  · rw [mem_arcNew _ _ hv]
    constructor
    · rintro (h | h)
      · rcases rtg_split (R := fun x y => (x, y) ∈ A) hcl hv h with h' | ⟨h', _⟩
        · exact Or.inl h'
        · exact Or.inr h'
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (rtg_mono (fun x y h => h.1) h)

end Arc

theorem arc_main {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (k : ℕ) :
    arcDP p k ∅ ≤ Adaptive p k := by
  have hw0 : ∀ A, 0 ≤ arcWeight p A := fun A =>
    pw_nonneg (r := fun a : V × V => p a.1 a.2) (fun a => hp a.1 a.2) A
  have hw1 : ∑ A, arcWeight p A = 1 := sum_pw (fun a : V × V => p a.1 a.2)
  by_cases hV : (Finset.univ : Finset V).Nonempty
  · let g : ℕ → Finset V → V := fun m W => Classical.choose (Finset.exists_mem_eq_sup' hV
        (fun v => ∑ A : Finset (V × V), arcWeight p A * arcDP p m (W ∪ arcNew A W v)))
    have hDP : ∀ m W, arcDP p (m + 1) W =
        ∑ A, pw (fun a : V × V => p a.1 a.2) A * arcDP p m (W ∪ arcNew A W (g m W)) := by
      intro m W
      rw [arcDP, dif_pos hV]
      exact (Classical.choose_spec (Finset.exists_mem_eq_sup' hV _)).2
    have hval := grn_value (fun a : V × V => p a.1 a.2) arcNew arcD g (arcDP p)
      (fun W => by simp [arcDP]) hDP arc_hloc arc_hanti arc_hstop k ∅
    have hv : arcValue p (MeasureTheory.Measure.dirac ()) (gpol g k) = arcDP p k ∅ := by
      unfold arcValue
      rw [MeasureTheory.integral_dirac, ← hval]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [gpol_casc arcNew g k arcCascade arc_c1 arc_hstep A]
      rfl
    rw [← hv]
    apply le_csSup
    · refine ⟨Fintype.card V, ?_⟩
      rintro r ⟨Ω, _, μ, _, π, _, rfl⟩
      exact value_le_card μ _ hw0 hw1 _
    · exact ⟨Unit, inferInstance, _, inferInstance, gpol g k, gpol_meas g k, rfl⟩
  · have h0 : ∀ m, arcDP p m ∅ = 0 := by
      intro m; cases m <;> simp [arcDP, hV]
    rw [h0]
    apply Real.sSup_nonneg
    rintro r ⟨Ω, _, μ, _, π, _, rfl⟩
    exact value_nonneg μ _ hw0 _

section Edge
variable {V : Type} [Fintype V] [DecidableEq V]

def edgeD (W : Finset V) : Finset (Sym2 V) := Finset.univ.filter fun e => ∀ x ∈ e, x ∉ W

theorem mem_edgeCascade (E : Finset (Sym2 V)) (S : Finset V) (w : V) :
    w ∈ edgeCascade E S ↔ ∃ s ∈ S, Relation.ReflTransGen (fun x y => s(x, y) ∈ E ∧ x ≠ y) s w := by
  unfold edgeCascade ConnSet Conn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [SimpleGraph.reachable_comm, SimpleGraph.reachable_iff_reflTransGen]
  exact rtg_congr (fun x y => by simp [SimpleGraph.fromEdgeSet_adj])

theorem mem_edgeNew (E : Finset (Sym2 V)) (W : Finset V) {v : V} (hv : v ∉ W) (w : V) :
    w ∈ edgeNew E W v ↔
      Relation.ReflTransGen (fun x y => (s(x, y) ∈ E ∧ x ≠ y) ∧ x ∉ W ∧ y ∉ W) v w := by
  unfold edgeNew; rw [if_neg hv, mem_edgeCascade]
  simp only [Finset.mem_singleton, exists_eq_left]
  exact rtg_congr (fun x y => by simp [Finset.mem_filter, Sym2.mem_iff]; tauto)

theorem edge_c1 (E : Finset (Sym2 V)) (S : Finset V) (w : V) :
    w ∈ edgeCascade E S ↔ ∃ s ∈ S, w ∈ edgeCascade E {s} := by
  simp [mem_edgeCascade]

theorem edge_hloc (E E' : Finset (Sym2 V)) (W : Finset V) (v : V)
    (h : E ∩ edgeD W = E' ∩ edgeD W) : edgeNew E W v = edgeNew E' W v := by
  unfold edgeNew
  have : E.filter (fun e => ∀ x ∈ e, x ∉ W) = E'.filter (fun e => ∀ x ∈ e, x ∉ W) := by
    ext a
    have := Finset.ext_iff.mp h a
    simp only [edgeD, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
    tauto
  rw [this]

theorem edge_hanti (W W' : Finset V) (h : W ⊆ W') : edgeD W' ⊆ edgeD W := by
  intro a ha
  simp only [edgeD, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact fun x hx h' => ha x hx (h h')

theorem edge_hstop (E E' : Finset (Sym2 V)) (W : Finset V) (v : V)
    (h : E ∩ (edgeD W \ edgeD (W ∪ edgeNew E W v)) =
      E' ∩ (edgeD W \ edgeD (W ∪ edgeNew E W v))) :
    edgeNew E' W v = edgeNew E W v := by
  by_cases hv : v ∈ W
  · simp [edgeNew, hv]
  ext w
  rw [mem_edgeNew _ _ hv, mem_edgeNew _ _ hv]
  apply rtg_agree
  intro x hx y
  have hxW : x ∉ W := rtg_out hv hx
  have hxN : x ∈ edgeNew E W v := (mem_edgeNew _ _ hv x).2 hx
  by_cases hy : y ∈ W
  · simp [hy]
  have := Finset.ext_iff.mp h s(x, y)
  simp [edgeD, Sym2.mem_iff, hxW, hy, hxN] at this
  simp [hxW, hy, this]

theorem edge_hstep (E : Finset (Sym2 V)) (S : Finset V) (v : V) :
    edgeCascade E {v} ∪ edgeCascade E S = edgeCascade E S ∪ edgeNew E (edgeCascade E S) v := by
  set W := edgeCascade E S with hWdef
  have hcl : ∀ x y, (s(x, y) ∈ E ∧ x ≠ y) → x ∈ W → y ∈ W := by
    intro x y hxy hx
    rw [hWdef, mem_edgeCascade] at hx ⊢
    obtain ⟨s, hs, h⟩ := hx; exact ⟨s, hs, h.tail hxy⟩
  have hv1 : ∀ w, w ∈ edgeCascade E {v} ↔
      Relation.ReflTransGen (fun x y => s(x, y) ∈ E ∧ x ≠ y) v w := by
    intro w; rw [mem_edgeCascade]; simp
  ext w
  simp only [Finset.mem_union, hv1]
  by_cases hv : v ∈ W
  · simp only [edgeNew, if_pos hv, Finset.notMem_empty, or_false]
    constructor
    · rintro (h | h)
      · exact rtg_stay (R := fun x y => s(x, y) ∈ E ∧ x ≠ y) hcl hv h
      · exact h
    · exact Or.inr
  · rw [mem_edgeNew _ _ hv]
    constructor
    · rintro (h | h)
      · rcases rtg_split (R := fun x y => s(x, y) ∈ E ∧ x ≠ y) hcl hv h with h' | ⟨h', _⟩
        · exact Or.inl h'
        · exact Or.inr h'
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (rtg_mono (fun x y h => h.1) h)

end Edge

theorem edge_main {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (k : ℕ) :
    edgeDP q k ∅ ≤ edgeAdaptive q k := by
  have hw0 : ∀ E, 0 ≤ edgeWeight q E := fun E => pw_nonneg (r := q) hq E
  have hw1 : ∑ E, edgeWeight q E = 1 := sum_pw q
  by_cases hV : (Finset.univ : Finset V).Nonempty
  · let g : ℕ → Finset V → V := fun m W => Classical.choose (Finset.exists_mem_eq_sup' hV
        (fun v => ∑ E : Finset (Sym2 V), edgeWeight q E * edgeDP q m (W ∪ edgeNew E W v)))
    have hDP : ∀ m W, edgeDP q (m + 1) W =
        ∑ E, pw q E * edgeDP q m (W ∪ edgeNew E W (g m W)) := by
      intro m W
      rw [edgeDP, dif_pos hV]
      exact (Classical.choose_spec (Finset.exists_mem_eq_sup' hV _)).2
    have hval := grn_value q edgeNew edgeD g (edgeDP q)
      (fun W => by simp [edgeDP]) hDP edge_hloc edge_hanti edge_hstop k ∅
    have hv : edgeValue q (MeasureTheory.Measure.dirac ()) (gpol g k) = edgeDP q k ∅ := by
      unfold edgeValue
      rw [MeasureTheory.integral_dirac, ← hval]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [gpol_casc edgeNew g k edgeCascade edge_c1 edge_hstep E]
      rfl
    rw [← hv]
    apply le_csSup
    · refine ⟨Fintype.card V, ?_⟩
      rintro r ⟨Ω, _, μ, _, π, _, rfl⟩
      exact value_le_card μ _ hw0 hw1 _
    · exact ⟨Unit, inferInstance, _, inferInstance, gpol g k, gpol_meas g k, rfl⟩
  · have h0 : ∀ m, edgeDP q m ∅ = 0 := by
      intro m; cases m <;> simp [edgeDP, hV]
    rw [h0]
    apply Real.sSup_nonneg
    rintro r ⟨Ω, _, μ, _, π, _, rfl⟩
    exact value_nonneg μ _ hw0 _

end IMA_A3

theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (k : ℕ) :
    InflMaxAdapt.edgeDP q k ∅ ≤ InflMaxAdapt.edgeAdaptive q k :=
  IMA_A3.edge_main q hq k
