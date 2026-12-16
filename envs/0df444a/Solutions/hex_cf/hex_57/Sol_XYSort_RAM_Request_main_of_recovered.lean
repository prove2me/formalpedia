-- Prove2me | solution 1 for XYSort.RAM.Request.main_of_recovered
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:03:10.498485+00:00
-- url     : https://prove2.me/submissions/898deba7-2c5d-47e1-bbfe-0b8f7ad5676f

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_b8.hex_9e.Thm_XYSort_RAM_Endpt_main_of_rows
import Theorems.hex_f5.hex_bf.Thm_XYSort_RAM_Request_findPivots_run

-- Solutions.WordSample
section
namespace XYSort
open Finset
namespace WordDraw
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable (k : ι → ℕ) (hk : ∀ i, 0 < k i)
/-- One fresh radix-B word per coordinate. The coordinate is accepted only
in the initial whole number of equal-length blocks. -/
def accept (w : ι → Fin B) : Prop :=
  ∀ i, (w i).val < B / k i * k i

def accepted (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) : Finset (ι → Fin B) :=
  univ.filter fun w => (∀ i, (w i).val < B / k i * k i) ∧ draw k hk w ∈ event

def failures (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) : Finset (ι → Fin B) :=
  univ.filter fun w => ¬(∀ i, (w i).val < B / k i * k i) ∨ draw k hk w ∈ event

omit [Fintype ι] [DecidableEq ι] in
private theorem combine_lt (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) (i : ι) :
    (v i).val + (q i).val * k i < B / k i * k i := by
  have h := Nat.mul_le_mul_right (k i) (show (q i).val+1 ≤ B / k i from (q i).isLt)
  rw [Nat.succ_mul] at h
  omega

def combine (B : ℕ) (k : ι → ℕ) (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i))
    (i : ι) : Fin B :=
  ⟨(v i).val + (q i).val * k i, (combine_lt k v q i).trans_le (Nat.div_mul_le_self B _)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem draw_combine (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) :
    draw k hk (combine B k v q) = v := by
  funext i
  apply Fin.ext
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt (v i).isLt)

omit [Fintype ι] [DecidableEq ι] in
include hk in
private theorem div_combine (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) (i : ι) :
    (combine B k v q i).val / k i = (q i).val := by
  change ((v i).val + (q i).val * k i) / k i = (q i).val
  rw [Nat.add_mul_div_right _ _ (hk i),Nat.div_eq_of_lt (v i).isLt,zero_add]

/-- Every successful output has exactly the same number of preimages.
Thus conditioning all words on acceptance gives the product of the
independent uniform draws even with different coordinate sizes. -/
theorem accepted_count (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) :
    (accepted B k hk event).card = event.card * Fintype.card (∀ i, Fin (B / k i)) := by
  let C := event ×ˢ (univ : Finset (∀ i, Fin (B / k i)))
  have count : C.card = event.card * Fintype.card (∀ i, Fin (B / k i)) := by
    unfold C; rw [card_product,card_univ]
  rw [← count]
  symm
  refine card_bij (fun p _ => combine B k p.1 p.2) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,combine_lt k p.1 p.2,
      by rw [draw_combine]; exact (mem_product.mp hp).1⟩
  · rintro ⟨v,q⟩ _ ⟨v',q'⟩ _ he
    change combine B k v q = combine B k v' q' at he
    apply Prod.ext
    · exact (draw_combine k hk v q).symm.trans
        ((congrArg (draw k hk) he).trans (draw_combine k hk v' q'))
    · funext i
      apply Fin.ext
      exact (div_combine k hk v q i).symm.trans
        ((congrArg (fun w => (w i).val / k i) he).trans (div_combine k hk v' q' i))
  · intro w hw
    obtain ⟨ha,hv⟩ := (mem_filter.mp hw).2
    let q : ∀ i, Fin (B / k i) := fun i =>
      ⟨(w i).val / k i,(Nat.div_lt_iff_lt_mul (hk i)).mpr (ha i)⟩
    refine ⟨(draw k hk w,q),mem_product.mpr ⟨hv,mem_univ _⟩,?_⟩
    exact funext fun i => Fin.ext (Nat.mod_add_div' (w i).val (k i))

def miss (B : ℕ) (k : ι → ℕ) (i : ι) : Finset (ι → Fin B) :=
  univ.filter fun w => B / k i * k i ≤ (w i).val

/-- Swapping a fresh word into coordinate i and saving its offset in
the leftover block shows that the chance of that rejection is at most kᵢ/B. -/
theorem miss_count (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i) (i : ι) :
    (miss B k i).card * B ≤ k i * Fintype.card (ι → Fin B) := by
  let T := miss B k i ×ˢ (univ : Finset (Fin B))
  let U := range (k i) ×ˢ (univ : Finset (ι → Fin B))
  let p := B / k i * k i
  let f (z : (ι → Fin B) × Fin B) := ((z.1 i).val - p,Function.update z.1 i z.2)
  have h : T.card ≤ U.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      have upper : B < p + k i := Nat.lt_div_mul_add (hk i)
      have good : (z.1 i).val - p < k i := by have := hk i; omega
      exact mem_product.mpr ⟨mem_range.mpr good,mem_univ _⟩
    · rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
      have hi : p ≤ (x i).val := (mem_filter.mp (mem_product.mp hx).1).2
      have hj : p ≤ (y i).val := (mem_filter.mp (mem_product.mp hy).1).2
      have sub : (x i).val - p = (y i).val - p := congrArg Prod.fst he
      have eq : Function.update x i b = Function.update y i c := congrArg Prod.snd he
      apply Prod.ext
      · funext j
        by_cases e : j = i
        · subst j; exact Fin.ext (show (x i).val = (y i).val by omega)
        · simpa [e] using congrFun eq j
      · simpa using congrFun eq i
  simpa only [T,U,card_product,card_univ,Fintype.card_fin,card_range] using h

theorem accepted_fraction (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) :
    (accepted B k hk event).card * Fintype.card (∀ i, Fin (k i)) ≤
      event.card * Fintype.card (ι → Fin B) := by
  rw [accepted_count,mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [Fintype.card_pi,Fintype.card_fin,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.div_mul_le_self B (k i))

/-- A single union bound pays for all rejections and the original event
on independent draws, with no factor from conditioning. -/
theorem probability (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i) (hb : 0 < B)
    (bad : Finset (∀ i, Fin (k i))) :
    ((failures B k hk bad).card:ℝ) / Fintype.card (ι → Fin B) ≤
      (bad.card:ℝ) / Fintype.card (∀ i, Fin (k i)) + ∑ i, (k i:ℝ)/B := by
  let T := accepted B k hk bad
  let U := univ.biUnion (miss B k)
  have sub : failures B k hk bad ⊆ T ∪ U := by
    intro w hw
    by_cases h : accept k w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,((mem_filter.mp hw).2.resolve_left
        (not_not.mpr h))⟩)
    · unfold accept at h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,le_of_not_gt hi⟩⟩)
  have base : (0:ℝ) < B := Nat.cast_pos.mpr hb
  have words : (0:ℝ) < Fintype.card (ι → Fin B) := by
    rw [Fintype.card_fun,Fintype.card_fin]; positivity
  have outputs : (0:ℝ) < Fintype.card (∀ i, Fin (k i)) := by
    rw [Fintype.card_pi]
    exact Nat.cast_pos.mpr (prod_pos (fun i _ => by simpa using hk i))
  have hc : ((failures B k hk bad).card:ℝ) ≤ (T.card:ℝ) + ∑ i, ((miss B k i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le T.card))
  apply (div_le_div_of_nonneg_right hc words.le).trans
  rw [add_div]
  apply add_le_add
  · apply (div_le_div_iff₀ words outputs).mpr
    exact_mod_cast accepted_fraction B k hk bad
  · simp_rw [div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro i _
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    apply (div_le_div_iff₀ words base).mpr
    exact_mod_cast miss_count B k hk i

end WordDraw
def wordFailures {m k : ℕ} [NeZero k] (B : ℕ) (bad : Finset (Fin m → Fin k)) :
    Finset (Fin m → Fin B) :=
  WordDraw.failures B (fun _ => k) (fun _ => NeZero.pos k) bad

theorem mem_wordFailures {m k B : ℕ} [NeZero k] (bad : Finset (Fin m → Fin k))
    (w : Fin m → Fin B) :
    w ∈ wordFailures B bad ↔
      (∃ i, B / k * k ≤ (w i).val) ∨ wordSample k w ∈ bad := by
  simp [wordFailures,WordDraw.failures,wordSample]

theorem word_sample {m k B : ℕ} [NeZero k] (fit : k ≤ B) (bad : Finset (Fin m → Fin k)) :
    ((wordFailures B bad).card:ℝ) / Fintype.card (Fin m → Fin B) ≤
      (bad.card:ℝ) / Fintype.card (Fin m → Fin k) + (m:ℝ)*k/B := by
  have h := WordDraw.probability B (fun _ : Fin m => k) (fun _ => NeZero.pos k)
    ((NeZero.pos k).trans_le fit) bad
  simpa only [wordFailures,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_assoc] using h

end XYSort
end

-- Solutions.Pivots
section
namespace XYSort
open Finset Module
variable {m q : ℕ}
private theorem greedy_pivots (g : Fin m → Fin q → ℚ) (good : Finset (Fin m)) :
    ∃ P ⊆ good, LinearIndepOn ℚ g ↑P ∧
      ∀ t ∈ good, t ∈ P ↔ g t ∉ Submodule.span ℚ (g '' ↑(P.filter fun j => j < t)) := by
  induction good using Finset.induction_on_max with
  | empty => exact ⟨∅,Subset.rfl,by simp,by simp⟩
  | insert a S later ih =>
    obtain ⟨P,hP,li,greedy⟩ := ih
    have hp : ∀ j ∈ P, j < a := fun j hj => later j (hP hj)
    have eq : P.filter (fun j => j < a) = P := filter_true_of_mem hp
    by_cases h : g a ∈ Submodule.span ℚ (g '' ↑P)
    · refine ⟨P,hP.trans (subset_insert _ _),li,?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · rw [eq]
        exact ⟨fun m => (lt_irrefl t (hp t m)).elim, fun no => (no h).elim⟩
      · exact greedy t ht
    · refine ⟨insert a P,insert_subset_insert a hP,?_,?_⟩
      · rw [coe_insert]
        exact li.insert h
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simp [filter_insert,eq,h]
      · have lt := later t ht
        rw [filter_insert,if_neg (not_lt_of_ge lt.le),mem_insert,or_iff_right lt.ne]
        exact greedy t ht

private theorem realize_pivots (g : Fin m → Fin q → ℚ) (P : Finset (Fin m))
    (li : LinearIndepOn ℚ g ↑P) (v : Fin m → ℚ) :
    ∃ u : Fin q → ℚ, ∀ j ∈ P, ∑ i, g j i * u i = v j := by
  change LinearIndependent ℚ (fun j : P => g j) at li
  let b := Basis.span li
  let V : P → ℚ := fun j => v j
  obtain ⟨f,hf⟩ := (b.constr ℚ V).exists_extend
  let e := Pi.basisFun ℚ (Fin q)
  refine ⟨fun i => f (e i),?_⟩
  intro j hj
  have eval := congrArg f (e.sum_repr (g j))
  simp only [e,Pi.basisFun_repr,map_sum,map_smul,smul_eq_mul] at eval
  refine eval.trans ?_
  have h := LinearMap.congr_fun hf (b ⟨j,hj⟩)
  rw [Basis.constr_basis] at h
  simpa [b,Basis.span_apply,V] using h

/-- Scan rows in increasing order. A dropped row has a representation in
earlier pivots. A retained row represents itself. -/
theorem chronological_pivots (g : Fin m → Fin q → ℚ) (good : Finset (Fin m)) :
    ∃ (P : Finset (Fin m)) (α : Fin m → Fin m → ℚ), PivotBasis g good P α := by
  classical
  obtain ⟨P,hP,li,greedy⟩ := greedy_pivots g good
  have coeff (t : Fin m) (ht : t ∈ good) :
      ∃ c : Fin m → ℚ, ∑ j ∈ P.filter (fun j => j ≤ t), c j • g j = g t := by
    apply (Submodule.mem_span_image_finset_iff_exists_fun' ℚ).mp
    by_cases hp : t ∈ P
    · exact Submodule.subset_span ⟨t,mem_filter.mpr ⟨hp,le_rfl⟩,rfl⟩
    · have h := not_not.mp (mt (greedy t ht).mpr hp)
      refine Submodule.span_mono (Set.image_mono ?_) h
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨a,b.le⟩
  choose! c hc using coeff
  let α (t j : Fin m) := if j ∈ P ∧ j ≤ t then c t j else 0
  refine ⟨P,α,hP,li,?_,greedy,?_,?_,realize_pivots g P li⟩
  · simpa [Module.finrank_pi] using li.fintype_card_le_finrank
  · intro t j h
    apply if_neg
    exact fun e => h.elim (fun h' => h' e.1) (fun h' => h'.not_ge e.2)
  · intro t ht
    refine Eq.trans ?_ (hc t ht)
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro j hj
    by_cases h : j ≤ t <;> simp [α,hj,h]

namespace PivotBasis
variable {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)} {α : Fin m → Fin m → ℚ}
/-- Select as many columns as pivot rows and invert this square submatrix.
All the earlier row expansions still hold after the column restriction. -/
theorem square_columns (h : PivotBasis g good P α) :
    ∃ C : Finset (Fin q), C.card = P.card ∧
      ∃ T : (P → ℚ) ≃ₗ[ℚ] (C → ℚ),
        (∀ (v : P → ℚ) (j : P), ∑ i : C, g j i * T v i = v j) ∧
        (∀ (v : P → ℚ) (t : Fin m), t ∈ good →
          ∑ i : C, g t i * T v i = ∑ j : P, α t j * v j) := by
  classical
  let col (i : Fin q) (j : P) := g j i
  obtain ⟨S,_,_,hspan,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ col) (Set.empty_subset Set.univ)
  let C := S.toFinset
  have hc : (↑C : Set (Fin q)) = S := Set.coe_toFinset S
  have hi : LinearIndependent ℚ (fun i : C => col i) := by
    change LinearIndepOn ℚ col ↑C
    rwa [hc]
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range fun i : C => col i) := by
    have hS : Set.range (fun i : C => col i) = col '' S := by
      rw [← hc]
      exact (Set.image_eq_range col ↑C).symm
    rw [hS]
    intro v _
    obtain ⟨u,hu⟩ := h.realize (fun j => if hj : j ∈ P then v ⟨j,hj⟩ else 0)
    have eq : ∑ i, u i • col i = v := by
      ext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col]
      simp_rw [mul_comm (u _)]
      rw [hu _ j.property,dif_pos j.property]
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hspan ⟨i,Set.mem_univ _,rfl⟩)
  let b := Basis.mk hi hs
  have he (v : P → ℚ) (j : P) : ∑ i : C, g j i * b.equivFun v i = v j := by
    simpa [b,Basis.mk_apply,Finset.sum_apply,col,mul_comm] using congrFun (b.sum_equivFun v) j
  refine ⟨C,?_,b.equivFun,he,?_⟩
  · simpa [Module.finrank_pi] using (Module.finrank_eq_card_basis b).symm
  intro v t ht
  have eq (i : C) : g t i = ∑ j : P, α t j * g j i := by
    rw [sum_coe_sort P (fun j => α t j * g j i)]
    simpa [Finset.sum_apply] using congrFun (h.expansion _ ht).symm i
  simp_rw [eq, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,he v j]

end PivotBasis
end XYSort
end

-- Solutions.Forest
section
namespace XYSort.Forest
open Finset
variable {V I : Type}
variable [DecidableEq V]
variable {s : State V I} {u v x y : V} {c : I → ℤ}
theorem preserve (h : s.name x = s.name y) :
    (join s u v c).name x = (join s u v c).name y ∧
    ∀ i, (join s u v c).pot x i - (join s u v c).pot y i = s.pot x i - s.pot y i := by
  by_cases eq : s.name u = s.name v
  · simp [join,eq,h]
  by_cases hx : s.name x = s.name u
  · have hy := h.symm.trans hx
    simp [join,eq,hx,hy]
  · have hy : s.name y ≠ s.name u := fun he => hx (h.trans he)
    simp [join,eq,hy,h]

theorem joined (s : State V I) (u v : V) (c : I → ℤ) :
    (join s u v c).name u = (join s u v c).name v := by
  by_cases eq : s.name u = s.name v
  · simp [join,eq]
  · simp [join,eq,Ne.symm eq]

theorem cases_join (h : (join s u v c).name x = (join s u v c).name y) :
    s.name x = s.name y ∨
    (s.name u ≠ s.name v ∧ s.name x = s.name u ∧ s.name y = s.name v) ∨
    (s.name u ≠ s.name v ∧ s.name y = s.name u ∧ s.name x = s.name v) := by
  by_cases eq : s.name u = s.name v
  · left; simpa [join,eq] using h
  simp only [join, if_neg eq] at h
  by_cases hx : s.name x = s.name u <;> by_cases hy : s.name y = s.name u
  · exact Or.inl (hx.trans hy.symm)
  · exact Or.inr (Or.inl ⟨eq,hx,by simpa [hx,hy] using h.symm⟩)
  · exact Or.inr (Or.inr ⟨eq,hy,by simpa [hx,hy] using h⟩)
  · exact Or.inl (by simpa [hx,hy] using h)

variable (l r : ℕ → V) (e : ℕ → I → ℤ)
theorem persist {t T : ℕ} (h : t ≤ T)
    (eq : (scan l r e t).name x = (scan l r e t).name y) :
    (scan l r e T).name x = (scan l r e T).name y ∧
    ∀ i, (scan l r e T).pot x i - (scan l r e T).pot y i =
      (scan l r e t).pot x i - (scan l r e t).pot y i := by
  induction T, h using Nat.le_induction with
  | base => exact ⟨eq,fun _ => rfl⟩
  | succ T h ih =>
    obtain ⟨hn,hp⟩ := preserve (u := l T) (v := r T) (c := e T) ih.1
    exact ⟨hn,fun i => (hp i).trans (ih.2 i)⟩

theorem connected_iff (t : ℕ) : Connected l r t x y ↔
    (scan l r e t).name x = (scan l r e t).name y := by
  constructor
  · intro conn
    apply conn
    exact fun k hk => (persist l r e (t := k+1) hk
      (joined (scan l r e k) (l k) (r k) (e k))).1
  · induction t generalizing x y with
    | zero =>
      intro h f _
      exact congrArg f h
    | succ t ih =>
      intro h f hf
      have prev : ∀ k < t, f (l k) = f (r k) := fun k hk => hf k (by omega)
      have edge := hf t (by omega)
      rw [scan] at h
      rcases cases_join h with h|⟨_,h1,h2⟩|⟨_,h1,h2⟩
      · exact ih h f prev
      · exact (ih h1 f prev).trans (edge.trans (ih h2 f prev).symm)
      · exact ((ih h1 f prev).trans (edge.trans (ih h2 f prev).symm)).symm

theorem untouched (i : I) (t : ℕ) (h : ∀ k < t, taken l r e k → e k i = 0) (x : V) :
    (scan l r e t).pot x i = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have old := ih (fun k hk => h k (by omega))
    by_cases eq : (scan l r e t).name (l t) = (scan l r e t).name (r t)
    · simp [scan,join,eq,old]
    · simp [scan,join,eq,old,h t (by omega) eq]

theorem causal {t T : ℕ} (h : t ≤ T) (conn : Connected l r t x y)
    (i : I) (zero : ∀ k < t, taken l r e k → e k i = 0) :
    (scan l r e T).pot x i = (scan l r e T).pot y i := by
  have hp := (persist l r e h ((connected_iff l r e t).mp conn)).2 i
  rw [untouched l r e i t zero,untouched l r e i t zero] at hp
  omega

theorem bridge (ne : s.name u ≠ s.name v) (hu : s.name x = s.name u)
    (hv : s.name y = s.name v) (i : I) :
    (join s u v c).pot x i - (join s u v c).pot y i =
      (s.pot x i - s.pot u i) + c i + (s.pot v i - s.pot y i) := by
  simp only [join, if_neg ne, if_pos hu, if_neg (show s.name y ≠ s.name u from
    fun h => ne (h.symm.trans hv))]
  ring

variable [Fintype I]
omit [DecidableEq V] in
theorem eval_add (w : I → ℝ) (p q : I → ℤ) :
    eval w (p+q) = eval w p + eval w q := by
  simp [eval,add_mul,sum_add_distrib]

omit [DecidableEq V] in
theorem eval_sub (w : I → ℝ) (p q : I → ℤ) :
    eval w (p-q) = eval w p - eval w q := by
  simp [eval,sub_mul,sum_sub_distrib]

theorem exact_diff (w : I → ℝ) (a : V → ℝ) (t : ℕ)
    (labels : ∀ k < t, taken l r e k → eval w (e k) = a (l k) - a (r k))
    (h : (scan l r e t).name x = (scan l r e t).name y) :
    eval w ((scan l r e t).pot x - (scan l r e t).pot y) = a x - a y := by
  induction t generalizing x y with
  | zero =>
    have eq : x = y := h
    simp [eq,eval]
  | succ t ih =>
    let S := scan l r e t
    have old : ∀ {x y}, S.name x = S.name y →
        eval w (S.pot x - S.pot y) = a x - a y :=
      fun h => ih (fun k hk => labels k (by omega)) h
    have changeSide : ∀ {x y}, S.name (l t) ≠ S.name (r t) →
        S.name x = S.name (l t) → S.name y = S.name (r t) →
        eval w ((scan l r e (t+1)).pot x - (scan l r e (t+1)).pot y) = a x - a y := by
      intro x y ne hx hy
      have eq : (scan l r e (t+1)).pot x - (scan l r e (t+1)).pot y =
          (S.pot x - S.pot (l t)) + e t + (S.pot (r t) - S.pot y) :=
        funext (bridge (c := e t) ne hx hy)
      rw [eq,eval_add,eval_add,old hx,old hy.symm,labels t (by omega) ne]
      ring
    rw [scan] at h
    rcases cases_join h with he|⟨ne,hx,hy⟩|⟨ne,hy,hx⟩
    · have eq : (scan l r e (t+1)).pot x - (scan l r e (t+1)).pot y = S.pot x - S.pot y :=
        funext (preserve (u := l t) (v := r t) (c := e t) he).2
      rw [eq,old he]
    · exact changeSide ne hx hy
    · have h' := changeSide ne hy hx
      rw [eval_sub] at h' ⊢
      linarith

omit [Fintype I] in
theorem pair_support (opp : V → V) {t T : ℕ} (ht : t ≤ T)
    (h : paired l r opp t x y)
    (i : I) (zero : ∀ k < t, taken l r e k → e k i = 0) :
    (phi (scan l r e T) opp x + phi (scan l r e T) opp y) i = 0 := by
  have h1 := causal l r e ht h.1 i zero
  have h2 := causal l r e ht h.2 i zero
  simp only [phi,Pi.add_apply,Pi.sub_apply]
  omega

theorem pair_value (opp : V → V) {t T : ℕ} (ht : t ≤ T)
    (h : paired l r opp t x y) (w : I → ℝ) (a : V → ℝ)
    (ha : ∀ v, a (opp v) = -a v)
    (labels : ∀ k < T, taken l r e k → eval w (e k) = a (l k) - a (r k)) :
    eval w (phi (scan l r e T) opp x + phi (scan l r e T) opp y) = 2 * (a x + a y) := by
  have h1 := exact_diff l r e w a T labels
    (persist l r e ht ((connected_iff l r e t).mp h.1)).1
  have h2 := exact_diff l r e w a T labels
    (persist l r e ht ((connected_iff l r e t).mp h.2)).1
  rw [eval_sub,ha] at h1 h2
  rw [eval_add,phi,phi,eval_sub,eval_sub]
  linarith

/-- Equation (1): integer coefficients use no variable absent from all earlier
kept labels. Evaluation doubles the true gap, independently of the final roots. -/
theorem good_comparison (opp : V → V) {t T : ℕ} (ht : t ≤ T)
    (hxy : paired l r opp t x y) (huv : paired l r opp t u v)
    (w : I → ℝ) (a : V → ℝ) (ha : ∀ z, a (opp z) = -a z)
    (labels : ∀ k < T, taken l r e k → eval w (e k) = a (l k) - a (r k)) :
    let Φ := phi (scan l r e T) opp
    let C := Φ x + Φ y + (Φ u + Φ v)
    (∀ i, (∀ k < t, taken l r e k → e k i = 0) → C i = 0) ∧
      eval w C = 2 * (a x + a y + (a u + a v)) := by
  dsimp only
  constructor
  · intro i zero
    rw [Pi.add_apply,pair_support l r e opp ht hxy i zero,pair_support l r e opp ht huv i zero]
    rfl
  · rw [eval_add,pair_value l r e opp ht hxy w a ha labels,
         pair_value l r e opp ht huv w a ha labels]
    ring

end XYSort.Forest
end

-- Solutions.ForestSize
section
namespace XYSort.Forest
open Finset
variable {V I : Type} [DecidableEq V] [Fintype V]
variable (l r : ℕ → V) (e : ℕ → I → ℤ)
omit [Fintype V] in
theorem mem_kept {k t : ℕ} : k ∈ kept l r e t ↔ k < t ∧ taken l r e k := by
  simp only [kept,mem_filter,mem_range,taken]

theorem kept_count (t : ℕ) :
    (kept l r e t).card + (univ.image (scan l r e t).name).card ≤ Fintype.card V := by
  induction t with
  | zero => simp [kept,scan]
  | succ t ih =>
    let S := scan l r e t
    let u := l t
    let v := r t
    let C := univ.image S.name
    let C' := univ.image (join S u v (e t)).name
    by_cases eq : S.name u = S.name v
    · have k : kept l r e (t+1) = kept l r e t := by
        unfold kept
        rw [range_add_one,filter_insert,if_neg (not_not.mpr eq)]
      rw [k,scan]
      have sn : join S u v (e t) = S := if_pos eq
      exact sn.symm ▸ ih
    · have k : (kept l r e (t+1)).card = (kept l r e t).card+1 := by
        have hn : t ∉ kept l r e t := fun h => lt_irrefl t ((mem_kept l r e).mp h).1
        unfold kept at hn ⊢
        rw [range_add_one,filter_insert,if_pos eq,card_insert_of_notMem hn]
      have hu : S.name u ∈ C := mem_image_of_mem _ (mem_univ u)
      have sub : C' ⊆ C.erase (S.name u) := by
        intro z hz
        obtain ⟨w,_,rfl⟩ := mem_image.mp hz
        rw [mem_erase]
        simp only [join,if_neg eq]
        split
        · exact ⟨Ne.symm eq,mem_image_of_mem _ (mem_univ v)⟩
        · exact ⟨by assumption,mem_image_of_mem _ (mem_univ w)⟩
      have lt := card_le_card sub
      rw [card_erase_of_mem hu] at lt
      rw [k]
      change (kept l r e t).card + 1 + C'.card ≤ Fintype.card V
      change (kept l r e t).card + C.card ≤ Fintype.card V at ih
      have pos : 0 < C.card := card_pos.mpr ⟨_,hu⟩
      omega

theorem support_count {α : Type} [DecidableEq α] (used : ℕ → Finset α) (t B : ℕ)
    (h : ∀ k ∈ kept l r e t, (used k).card ≤ B) :
    ((kept l r e t).biUnion used).card ≤ Fintype.card V * B := by
  have hk := kept_count l r e t
  have hle : (kept l r e t).card ≤ Fintype.card V := by omega
  calc
    _ ≤ ∑ k ∈ kept l r e t, (used k).card := card_biUnion_le
    _ ≤ ∑ _ ∈ kept l r e t, B := sum_le_sum h
    _ = (kept l r e t).card * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hle

variable {S : State V I} {u v x y : V} {c : I → ℤ}
theorem block_grow (S : State V I) (u v x : V) (c : I → ℤ) :
    block S x ⊆ block (join S u v c) x := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(preserve (mem_filter.mp hz).2).1⟩

theorem block_add (ne : S.name u ≠ S.name v)
    (hu : S.name x = S.name u) (hv : S.name y = S.name v) :
    (block S x).card + (block S y).card ≤ (block (join S u v c) x).card := by
  have dis : Disjoint (block S x) (block S y) := by
    rw [disjoint_left]
    intro z hzx hzy
    exact ne (hu.symm.trans (((mem_filter.mp hzx).2).symm.trans (((mem_filter.mp hzy).2).trans hv)))
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  apply union_subset (block_grow _ _ _ _ _)
  intro z hz
  have nn := (mem_filter.mp (block_grow S u v y c hz)).2
  exact mem_filter.mpr ⟨mem_univ _,nn.trans ((preserve hv).1.trans
    ((joined S u v c).symm.trans (preserve hu).1.symm))⟩

variable [Fintype I]
theorem mass_add (a b : I → ℤ) : mass (a+b) ≤ mass a + mass b := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le _ _

theorem mass_symm (a b : I → ℤ) : mass (a-b) = mass (b-a) := by
  apply sum_congr rfl
  intro i _
  rw [ Pi.sub_apply, Pi.sub_apply, ← Int.natAbs_neg, neg_sub]

/-- A path joining components has two old subpaths and the single new edge. -/
private theorem cross_mass (B : ℕ) (hc : mass c ≤ B)
    (ne : S.name u ≠ S.name v) (hu : S.name x = S.name u)
    (hv : S.name y = S.name v)
    (hx : mass (S.pot x - S.pot u) + B ≤ (block S x).card * B)
    (hy : mass (S.pot y - S.pot v) + B ≤ (block S y).card * B) :
    mass ((join S u v c).pot x - (join S u v c).pot y) + B ≤
      (block (join S u v c) x).card * B := by
  have eq : (join S u v c).pot x - (join S u v c).pot y =
      (S.pot x - S.pot u) + c + (S.pot v - S.pot y) := funext (bridge ne hu hv)
  rw [eq]
  apply le_trans _ (Nat.mul_le_mul_right B (block_add ne hu hv))
  rw [Nat.add_mul]
  have h1 := mass_add (S.pot x - S.pot u) c
  have h2 := mass_add (S.pot x - S.pot u + c) (S.pot v - S.pot y)
  rw [mass_symm (S.pot v) _] at h2
  omega

theorem path_mass {t B : ℕ} (hc : ∀ k ∈ kept l r e t, mass (e k) ≤ B)
    (h : (scan l r e t).name x = (scan l r e t).name y) :
    mass ((scan l r e t).pot x - (scan l r e t).pot y) + B ≤
      (block (scan l r e t) x).card * B := by
  induction t generalizing x y with
  | zero =>
    have pos : 0 < (block (scan l r e 0) x).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    simpa [scan,mass] using Nat.le_mul_of_pos_left B pos
  | succ t ih =>
    let S := scan l r e t
    have old : ∀ {x y}, S.name x = S.name y →
        mass (S.pot x - S.pot y) + B ≤ (block S x).card * B := by
      intro x y hxy
      apply ih _ hxy
      intro k hk
      rw [mem_kept] at hk
      exact hc k ((mem_kept l r e).mpr ⟨by omega,hk.2⟩)
    have edge : S.name (l t) ≠ S.name (r t) → mass (e t) ≤ B :=
      fun ne => hc t ((mem_kept l r e).mpr ⟨by omega,ne⟩)
    rw [scan] at h ⊢
    rcases cases_join h with ho|⟨ne,hx,hy⟩|⟨ne,hy,hx⟩
    · have eq : (join S (l t) (r t) (e t)).pot x - (join S (l t) (r t) (e t)).pot y =
          S.pot x - S.pot y := funext (preserve ho).2
      change mass ((join S (l t) (r t) (e t)).pot x - (join S (l t) (r t) (e t)).pot y)
        + B ≤ _
      rw [eq]
      exact (old ho).trans (Nat.mul_le_mul_right B (card_le_card (block_grow _ _ _ _ _)))
    · exact cross_mass B (edge ne) ne hx hy (old hx) (old hy)
    · have beq : block (join S (l t) (r t) (e t)) x = block (join S (l t) (r t) (e t)) y := by
        change (join S (l t) (r t) (e t)).name x = (join S (l t) (r t) (e t)).name y at h
        unfold block
        rw [h]
      rw [mass_symm]
      exact (cross_mass B (edge ne) ne hy hx (old hy) (old hx)).trans
        (Nat.mul_le_mul_right _ (le_of_eq (congrArg card beq.symm)))

theorem diff_mass {t B : ℕ} (hc : ∀ k ∈ kept l r e t, mass (e k) ≤ B)
    (h : Connected l r t x y) :
    mass ((scan l r e t).pot x - (scan l r e t).pot y) ≤ Fintype.card V * B := by
  have bound := path_mass l r e hc ((connected_iff l r e t).mp h)
  exact (Nat.le_add_right _ B).trans (bound.trans
    (Nat.mul_le_mul_right B (card_le_univ _)))

theorem pair_mass {t T B : ℕ} (opp : V → V) (ht : t ≤ T)
    (hc : ∀ k ∈ kept l r e T, mass (e k) ≤ B) (h : paired l r opp t x y) :
    mass (phi (scan l r e T) opp x + phi (scan l r e T) opp y) ≤ 2 * Fintype.card V * B := by
  let S := scan l r e T
  have up (p q : V) (hc : Connected l r t p q) : Connected l r T p q :=
    fun f hf => hc f fun k hk => hf k (by omega)
  have eq : phi S opp x + phi S opp y =
      (S.pot x - S.pot (opp y)) + (S.pot y - S.pot (opp x)) := by
    funext i
    simp only [phi, Pi.add_apply, Pi.sub_apply]
    ring
  change mass (phi S opp x + phi S opp y) ≤ _
  rw [eq,Nat.mul_assoc,two_mul]
  exact (mass_add _ _).trans (Nat.add_le_add
    (diff_mass l r e hc (up _ _ h.1)) (diff_mass l r e hc (up _ _ h.2)))

theorem good_mass {t T B : ℕ} (opp : V → V) (ht : t ≤ T)
    (hc : ∀ k ∈ kept l r e T, mass (e k) ≤ B)
    (hxy : paired l r opp t x y) (huv : paired l r opp t u v) :
    let Φ := phi (scan l r e T) opp
    mass (Φ x + Φ y + (Φ u + Φ v)) ≤ 4 * Fintype.card V * B := by
  intro Φ
  have hx := pair_mass l r e opp ht hc hxy
  have hu := pair_mass l r e opp ht hc huv
  exact (mass_add _ _).trans ((Nat.add_le_add hx hu).trans (le_of_eq (by ring)))

end XYSort.Forest
end

-- Solutions.ComparisonTail
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem divsum {α : Type} (s : Finset α) (f : α → ℝ) (y : ℝ) : (∑ a ∈ s, f a) / y = ∑ a ∈ s, f a / y := by simp_rw [div_eq_mul_inv, sum_mul]

private theorem single_moment (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp (-(if p w then 1 else 0 : ℝ))) ≤
    Real.exp (-(((univ.filter p).card : ℝ) / Fintype.card Ω) / 2) * Fintype.card Ω := by
  have h1 : Real.exp (-1) ≤ (1:ℝ)/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 1]
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 - (if p w then 1 else 0 : ℝ) / 2) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (-(((univ.filter p).card : ℝ) / Fintype.card Ω) / 2 + 1) * Fintype.card Ω := by
      rw [sum_sub_distrib, ← divsum, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem comparison_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) :
    ((univ.filter (fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card ≤ k)).card : ℝ) ≤
      Real.exp ((k:ℝ) - μ/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => S x ≤ k)
  let f := fun i w => Real.exp (-(if bad i w then 1 else 0 : ℝ))
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp (-(S x : ℝ)) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp (-(S x : ℝ))) ≤
      Real.exp (-(μ / 2)) * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (-(q i) / 2) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_moment (bad i)
      _ = Real.exp (-(∑ i, q i) / 2) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, ← divsum, sum_neg_distrib,
          prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Real.exp_le_exp.mpr
        change μ ≤ ∑ i, q i at hμ
        linarith
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp k * Real.exp (-(S x : ℝ)) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x : Fin s → Ω, Real.exp k * Real.exp (-(S x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

end XYSort
end

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

end XYSort
end

-- Solutions.Growth
section
namespace XYSort
open Finset
variable {n M q b T : ℕ}
/-- The first b requests in a set, in chronological order. -/
def early (b : ℕ) (S : Finset (Fin M)) :=
  S.filter (fun i => (S.filter (· < i)).card < b)

theorem early_card_le (b : ℕ) (S : Finset (Fin M)) : (early b S).card ≤ b := by
  by_cases h : (early b S).Nonempty
  · let i := (early b S).max' h
    have hi := (mem_filter.mp ((early b S).max'_mem h)).2
    have sub : early b S ⊆ insert i (S.filter (· < i)) := by
      intro j hj
      have hj' : j ≤ i := (early b S).le_max' j hj
      rcases hj'.eq_or_lt with e|lt
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hj).1,lt⟩)
    apply (card_le_card sub).trans
    rw [card_insert_of_notMem (by simp)]
    exact hi
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem early_card (b : ℕ) (S : Finset (Fin M)) (hs : b ≤ S.card) :
    (early b S).card = b := by
  apply le_antisymm (early_card_le b S)
  by_cases h : (S \ early b S).Nonempty
  · let i := (S \ early b S).min' h
    have hi : i ∈ S \ early b S := min'_mem _ _
    obtain ⟨his,hin⟩ := mem_sdiff.mp hi
    have hb : b ≤ (S.filter (· < i)).card :=
      le_of_not_gt fun lt => hin (mem_filter.mpr ⟨his,lt⟩)
    apply hb.trans
    apply card_le_card
    intro j hj
    obtain ⟨hjs,hji⟩ := mem_filter.mp hj
    by_contra hne
    have : i ≤ j := min'_le _ j (mem_sdiff.mpr ⟨hjs,hne⟩)
    exact (not_le.mpr hji) this
  · exact hs.trans (card_le_card fun i hi => by
      by_contra hn
      exact h ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩)

theorem early_before {S : Finset (Fin M)} {i j : Fin M}
    (hi : i ∈ early b S) (hj : j ∈ S) (hne : j ∉ early b S) : i < j := by
  by_contra! ge
  apply hne
  refine mem_filter.mpr ⟨hj,lt_of_le_of_lt (card_le_card ?_) (mem_filter.mp hi).2⟩
  intro k hk
  exact mem_filter.mpr ⟨(mem_filter.mp hk).1,lt_of_lt_of_le (mem_filter.mp hk).2 ge⟩

def comp (c : Fin n → Fin n) (v : Fin n) :=
  univ.filter fun u => c u = c v

def level (c : Fin n → Fin n) (v : Fin n) := Nat.log 2 (comp c v).card

def charge (c : Fin n → Fin n) (l r : Fin n) :=
  if (comp c l).card ≤ (comp c r).card then l else r

abbrev ReqKey (n q : ℕ) := Fin q × Fin n × ℕ

def reqKeys (n q : ℕ) : Finset (ReqKey n q) :=
  univ ×ˢ (univ ×ˢ range (Nat.log 2 n + 1))

def reqKey (c : Fin n → Fin n) (l r : Fin n) (t : Fin q) : ReqKey n q :=
  (t, charge c l r, level c (charge c l r))

def reqGroup (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q) (r : ℕ) (g : ReqKey n q) :=
  univ.filter (fun i => C r i (L i) ≠ C r i (R i) ∧ reqKey (C r i) (L i) (R i) (tag i) = g)

theorem level_le (c : Fin n → Fin n) (v : Fin n) : level c v ≤ Nat.log 2 n :=
  Nat.log_mono_right (by simpa using card_le_univ (comp c v))

theorem key_mem (c : Fin n → Fin n) (l r : Fin n) (t : Fin q) :
    reqKey c l r t ∈ reqKeys n q := by
  simp only [reqKey,reqKeys,mem_product,mem_univ,mem_range,true_and]
  exact Nat.lt_succ_of_le (level_le _ _)

theorem level_mono {c c' : Fin n → Fin n}
    (h : ∀ u v, c u = c v → c' u = c' v) (v : Fin n) :
    level c v ≤ level c' v := by
  apply Nat.log_mono_right
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,h u v (mem_filter.mp hu).2⟩

theorem charged_gain {c c' : Fin n → Fin n} (h : ∀ u v, c u = c v → c' u = c' v)
    (l r : Fin n) (hne : c l ≠ c r) (he : c' l = c' r) :
    level c (charge c l r) + 1 ≤ level c' (charge c l r) := by
  let v := charge c l r
  have hvl : (comp c v).card ≤ (comp c l).card := by
    simp only [v,charge]; split <;> omega
  have hvr : (comp c v).card ≤ (comp c r).card := by
    simp only [v,charge]; split <;> omega
  have hcv : c' v = c' l := by
    simp only [v,charge]; split <;> simp [he]
  have disj : Disjoint (comp c l) (comp c r) := by
    apply disjoint_left.mpr
    intro u hl hr
    exact hne ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hr).2)
  have sub : comp c l ∪ comp c r ⊆ comp c' v := by
    intro u hu
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [hcv]
    rcases mem_union.mp hu with hl | hr
    · exact h _ _ (mem_filter.mp hl).2
    · exact (h _ _ (mem_filter.mp hr).2).trans he.symm
  have hpos : 0 < (comp c v).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hsum := card_le_card sub
  rw [card_union_of_disjoint disj] at hsum
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [pow_succ]
  change 2 ^ Nat.log 2 (comp c v).card * 2 ≤ (comp c' v).card
  have := Nat.pow_log_le_self 2 hpos.ne'
  omega

def exceptional (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q) (r b : ℕ) :=
  (reqKeys n q).biUnion fun g => early b (reqGroup C L R tag r g)

theorem exceptional_bound (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q) (r b : ℕ) :
    (exceptional C L R tag r b).card ≤ q*n*(Nat.log 2 n + 1)*b := by
  unfold exceptional
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => b) (fun _ _ => early_card_le b _)).trans
  simp [sum_const,reqKeys,card_product,mul_assoc]

theorem one_round_gain (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q) (r : ℕ)
    (hr : ∀ i u v, C r i u = C r i v → C (r+1) i u = C (r+1) i v)
    (ht : ∀ i j, i ≤ j → ∀ u v, C (r+1) i u = C (r+1) i v → C (r+1) j u = C (r+1) j v)
    (hit : ∀ g ∈ reqKeys n q, b ≤ (reqGroup C L R tag r g).card →
      ∃ i ∈ early b (reqGroup C L R tag r g), C (r+1) i (L i) = C (r+1) i (R i))
    (j : Fin M) (hjne : C r j (L j) ≠ C r j (R j)) (hj : j ∉ exceptional C L R tag r b) :
    level (C r j) (L j) + level (C r j) (R j) + 1 ≤
    level (C (r+1) j) (L j) + level (C (r+1) j) (R j) := by
  let g := reqKey (C r j) (L j) (R j) (tag j)
  let S := reqGroup C L R tag r g
  have hg : g ∈ reqKeys n q := key_mem _ _ _ _
  have hjs : j ∈ S := mem_filter.mpr ⟨mem_univ _,hjne,rfl⟩
  have hjnearly : j ∉ early b S := fun h => hj (mem_biUnion.mpr ⟨g,hg,h⟩)
  have hsize : b ≤ S.card := by
    by_contra! h
    exact hjnearly (mem_filter.mpr ⟨hjs,(card_filter_le S (· < j)).trans_lt h⟩)
  obtain ⟨i,hi,join⟩ := hit g hg hsize
  have hij := early_before hi hjs hjnearly
  have his : i ∈ S := (mem_filter.mp hi).1
  obtain ⟨hine,heq⟩ := (mem_filter.mp his).2
  have same : charge (C r i) (L i) (R i) = charge (C r j) (L j) (R j) :=
    congrArg (fun k : ReqKey n q => k.2.1) heq
  have eqlevel : level (C r i) (charge (C r i) (L i) (R i)) =
      level (C r j) (charge (C r j) (L j) (R j)) :=
    congrArg (fun k : ReqKey n q => k.2.2) heq
  have step := (charged_gain (hr i) (L i) (R i) hine join).trans
    (level_mono (ht i j hij.le) _)
  rw [eqlevel,same] at step
  have hl := level_mono (hr j) (L j)
  have hu := level_mono (hr j) (R j)
  unfold charge at step
  split at step <;> omega

theorem growth_bound (C : ℕ → Fin M → Fin n → Fin n) (L R : Fin M → Fin n)
    (tag : Fin M → Fin q)
    (hr : ∀ r < T, ∀ i u v, C r i u = C r i v → C (r+1) i u = C (r+1) i v)
    (ht : ∀ r ≤ T, ∀ i j, i ≤ j → ∀ u v, C r i u = C r i v → C r j u = C r j v)
    (hT : 2 * Nat.log 2 n < T)
    (hit : ∀ r < T, ∀ g ∈ reqKeys n q, b ≤ (reqGroup C L R tag r g).card →
      ∃ i ∈ early b (reqGroup C L R tag r g), C (r+1) i (L i) = C (r+1) i (R i)) :
    (univ.filter (fun i => C T i (L i) ≠ C T i (R i))).card ≤ T * (q*n*(Nat.log 2 n + 1)*b) := by
  let B := fun r => exceptional C L R tag r b
  have sub : univ.filter (fun i => C T i (L i) ≠ C T i (R i)) ⊆ (range T).biUnion B := by
    intro i hi
    have hne : ∀ r ≤ T, C r i (L i) ≠ C r i (R i) := by
      intro r hrt he
      apply (mem_filter.mp hi).2
      suffices ∀ s, r ≤ s → s ≤ T → C s i (L i) = C s i (R i) from this T hrt le_rfl
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact fun _ => he
      | succ s hs ih => exact fun h => hr s h i _ _ (ih (by omega))
    by_contra he
    have gain : ∀ r ≤ T, r ≤ level (C r i) (L i) + level (C r i) (R i) := by
      intro r hrt
      induction r with
      | zero => omega
      | succ r ih =>
        have out : i ∉ B r := fun h => he (mem_biUnion.mpr ⟨r,mem_range.mpr hrt,h⟩)
        exact (Nat.succ_le_succ (ih (by omega))).trans
          (one_round_gain C L R tag r (hr r hrt) (ht (r+1) hrt) (hit r hrt)
            i (hne r (by omega)) out)
    have lim := gain T le_rfl
    have hl := level_le (C T i) (L i)
    have hu := level_le (C T i) (R i)
    omega
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa [sum_const] using sum_le_sum (s := range T)
    (fun r _ => exceptional_bound C L R tag r b)

end XYSort
end

-- Solutions.HitBound
section
namespace XYSort
open Finset
variable {n d r : ℕ} [NeZero d]
abbrev noHit (E : Finset (Fin n × Fin n)) (x : SubsetTape n d) : Prop :=
  ∀ e ∈ E, ¬ (x.1 e.1 = 0 ∧ x.2 e.2 = 0)

private def chosen (i : Fin n) (x : Fin n → Fin d) : ℝ :=
  if x i = 0 then d else 0

private theorem chosen_sum (i : Fin n) (f : (Fin n → Fin d) → ℝ)
    (hf : ∀ x v, f (Function.update x i v) = f x) :
    (∑ x, chosen i x * f x) = ∑ x, f x := by
  let swap : ((Fin n → Fin d) × Fin d) → ((Fin n → Fin d) × Fin d) :=
    fun z => (Function.update z.1 i z.2,z.1 i)
  have inv (z) : swap (swap z) = z := by simp [swap]
  have eq : (∑ z : (Fin n → Fin d) × Fin d, chosen i z.1 * f z.1) =
      ∑ z : (Fin n → Fin d) × Fin d, chosen i (swap z).1 * f (swap z).1 := by
    exact sum_bij' (fun z _ => swap z) (fun z _ => swap z)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun z _ => inv z) (fun z _ => inv z)
      (fun z _ => by rw [inv])
  simp only [Fintype.sum_prod_type, swap, hf, chosen, Function.update_self, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at eq
  have h : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  apply mul_left_cancel₀ h
  simpa only [chosen, ite_mul, zero_mul] using eq

private theorem chosen_mean (i : Fin n) :
    ∑ x : Fin n → Fin d, chosen i x = (Fintype.card (Fin n → Fin d) : ℝ) := by
  simpa using chosen_sum i (fun _ : Fin n → Fin d => 1) (fun _ _ => rfl)

private theorem joint_chosen (i j : Fin n) :
    (∑ x : Fin n → Fin d, chosen i x * chosen j x) =
     (if j = i then (d : ℝ) else 1) * Fintype.card (Fin n → Fin d) := by
  by_cases h : j = i
  · subst j
    have id (x : Fin n → Fin d) : chosen i x * chosen i x = (d : ℝ) * chosen i x := by
      unfold chosen; split <;> simp
    simp_rw [id]
    rw [← mul_sum, chosen_mean, if_true]
  · rw [chosen_sum i (chosen j) (by intros; simp [chosen,h]),chosen_mean,if_neg h,one_mul]

private def score (e : Fin n × Fin n) (x : SubsetTape n d) : ℝ :=
  chosen e.1 x.1 * chosen e.2 x.2

private theorem score_mean (e : Fin n × Fin n) :
    (∑ x : SubsetTape n d, score e x) = (Fintype.card (SubsetTape n d) : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [score, ← mul_sum, ← sum_mul, chosen_mean, SubsetTape, Fintype.card_prod, Nat.cast_mul]

private theorem score_joint (e f : Fin n × Fin n) :
    (∑ x : SubsetTape n d, score e x * score f x) =
      (if f.1 = e.1 then (d:ℝ) else 1) * (if f.2 = e.2 then (d:ℝ) else 1) *
        Fintype.card (SubsetTape n d) := by
  have rearr (x y : Fin n → Fin d) : score e (x,y) * score f (x,y) =
      chosen e.1 x * chosen f.1 x * (chosen e.2 y * chosen f.2 y) := by unfold score; ring
  rw [Fintype.sum_prod_type]
  simp only [rearr, ← mul_sum, ← sum_mul, joint_chosen, SubsetTape, Fintype.card_prod, Nat.cast_mul]
  ring

private theorem score_cov (e f : Fin n × Fin n) :
    (∑ x : SubsetTape n d, (score e x - 1) * (score f x - 1)) ≤
      ((if f = e then (d:ℝ)^2 else 0) + (if f.1 = e.1 then (d:ℝ) else 0) +
        (if f.2 = e.2 then (d:ℝ) else 0)) * Fintype.card (SubsetTape n d) := by
  have exp (x : SubsetTape n d) : (score e x - 1) * (score f x - 1) =
      score e x * score f x - score e x - score f x + 1 := by ring
  simp only [exp, sum_add_distrib,sum_sub_distrib,score_joint,score_mean,sum_const,
    card_univ,nsmul_eq_mul,mul_one,Prod.ext_iff]
  by_cases l : f.1 = e.1 <;> by_cases r : f.2 = e.2 <;>
    simp only [l, r, and_self, true_and, false_and, if_true, if_false,one_mul,mul_one] <;>
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (SubsetTape n d)),
      Nat.cast_nonneg (α := ℝ) d]

theorem hit_bound (E : Finset (Fin n × Fin n)) (hn : 0 < E.card)
    (hl : ∀ i, (E.filter (fun e => e.1 = i)).card ≤ 2*r)
    (hr : ∀ i, (E.filter (fun e => e.2 = i)).card ≤ 2*r) :
    ((univ.filter (fun x : SubsetTape n d => noHit E x)).card : ℝ) /
      (Fintype.card (SubsetTape n d) : ℝ) ≤ ((d:ℝ)^2 + 4*r*d) / E.card := by
  let C : ℝ := Fintype.card (SubsetTape n d)
  let S (x : SubsetTape n d) := ∑ e ∈ E, (score e x - 1)
  let B := univ.filter fun x : SubsetTape n d => noHit E x
  have cp : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  have hp : (0:ℝ) < E.card := Nat.cast_pos.mpr hn
  have off (x) (hx : x ∈ B) : S x = -(E.card : ℝ) := by
    have he (e) (h : e ∈ E) : score e x = 0 := by
      have hs : ¬ (x.1 e.1 = 0 ∧ x.2 e.2 = 0) := (mem_filter.mp hx).2 e h
      by_cases h1 : x.1 e.1 = 0
      · have h2 : x.2 e.2 ≠ 0 := fun eq => hs ⟨h1,eq⟩
        simp [score,chosen,h2]
      · simp [score,chosen,h1]
    unfold S
    rw [sum_sub_distrib,sum_eq_zero he,sum_const,nsmul_eq_mul,mul_one,zero_sub]
  have low : (B.card:ℝ) * (E.card:ℝ)^2 ≤ ∑ x : SubsetTape n d, (S x)^2 := by
    calc
      _ = ∑ _x ∈ B, (E.card:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ x ∈ B, (S x)^2 := by
        exact sum_congr rfl (fun x hx => by rw [off x hx,neg_sq])
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun x => sq_nonneg _)
  have one (e) (he : e ∈ E) :
      (∑ f ∈ E, ∑ x : SubsetTape n d, (score e x - 1) * (score f x - 1)) ≤
        ((d:ℝ)^2 + 4*r*d) * C := by
    apply (sum_le_sum (fun f _ => score_cov (d := d) e f)).trans
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ cp.le
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos he,← sum_filter,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have l : ((E.filter (fun f => f.1 = e.1)).card : ℝ) ≤ 2*r := by exact_mod_cast hl e.1
    have h : ((E.filter (fun f => f.2 = e.2)).card : ℝ) ≤ 2*r := by exact_mod_cast hr e.2
    linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)]
  have upper : (∑ x, (S x)^2) ≤ (E.card:ℝ) * (((d:ℝ)^2 + 4*r*d) * C) := by
    simp only [S, sq, sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (SubsetTape n d))) (t := E)]
    simpa only [sum_const,nsmul_eq_mul,sq] using sum_le_sum one
  apply (div_le_div_iff₀ cp hp).mpr
  apply le_of_mul_le_mul_left _ hp
  linarith only [low,upper]

theorem hit_bound_repeated (E : Finset (Fin n × Fin n)) (hn : 0 < E.card)
    (hl : ∀ i, (E.filter (fun e => e.1 = i)).card ≤ 2*r)
    (hr : ∀ i, (E.filter (fun e => e.2 = i)).card ≤ 2*r) (ℓ : ℕ) :
    ((univ.filter (fun xs : Fin ℓ → SubsetTape n d => ∀ i, noHit E (xs i))).card : ℝ) /
      (Fintype.card (Fin ℓ → SubsetTape n d) : ℝ) ≤ (((d:ℝ)^2 + 4*r*d) / E.card)^ℓ := by
  let P := fun x : SubsetTape n d => noHit E x
  let e : {xs : Fin ℓ → SubsetTape n d // ∀ i, P (xs i)} ≃ (Fin ℓ → {x // P x}) :=
    ⟨fun xs i => ⟨xs.1 i,xs.2 i⟩, fun ys => ⟨fun i => (ys i).1,fun i => (ys i).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_subtype,Fintype.card_fin] at he
  change ((univ.filter (fun xs : Fin ℓ → SubsetTape n d => ∀ i, P (xs i))).card : ℝ) / _ ≤ _
  rw [he,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (hit_bound (d := d) E hn hl hr) _

end XYSort
end

-- Solutions.Light
section
namespace XYSort
open Finset
variable {M n v q r : ℕ}
def crossInstances (tag : Fin M → Fin q) (V : Fin M → Fin v)
    (idx : Fin M → IndexPair n) (proj : IndexPair n → Fin n)
    (t : Fin q) (w : Fin v) (j : Fin n) :=
  univ.filter fun i => tag i = t ∧ V i = w ∧ proj (idx i) = j

/-- Chronological condition on the subsequence of light requests. -/
def lightAt (tag : Fin M → Fin q) (V : Fin M → Fin v)
    (idx : Fin M → IndexPair n) (proj : IndexPair n → Fin n) (r : ℕ) :=
  ∀ i, ((crossInstances tag V idx proj (tag i) (V i) (proj (idx i))).filter
    (fun j => j ≤ i)).card < r

def Light (tag : Fin M → Fin q) (L R : Fin M → Fin v)
    (idx : Fin M → IndexPair n) (r : ℕ) :=
  lightAt tag L idx Prod.fst r ∧ lightAt tag R idx Prod.fst r ∧
  lightAt tag L idx Prod.snd r ∧ lightAt tag R idx Prod.snd r

theorem light_count {tag : Fin M → Fin q} {V : Fin M → Fin v}
    {idx : Fin M → IndexPair n} {proj : IndexPair n → Fin n}
    (hl : lightAt tag V idx proj r) (t : Fin q) (w : Fin v) (j : Fin n) :
    (crossInstances tag V idx proj t w j).card ≤ r := by
  let S := crossInstances tag V idx proj t w j
  by_cases hs : S.Nonempty
  · let i := S.max' hs
    obtain ⟨h1,h2,h3⟩ := (mem_filter.mp (S.max'_mem hs)).2
    have h := hl i
    change tag i = t at h1
    change V i = w at h2
    change proj (idx i) = j at h3
    rw [h1,h2,h3] at h
    exact le_trans (card_le_card fun x hx => mem_filter.mpr ⟨hx,S.le_max' x hx⟩) h.le
  · change S.card ≤ r
    simp [not_nonempty_iff_eq_empty.mp hs]

variable (C : ℕ → Fin M → Fin v → Fin v) (L R : Fin M → Fin v)
  (tag : Fin M → Fin q) (idx : Fin M → IndexPair n)
def requestEdges (a b : ℕ) (g : ReqKey v q) :=
  (early b (reqGroup C L R tag a g)).image idx

theorem member_charged {a b : ℕ} {g : ReqKey v q} {i : Fin M}
    (hi : i ∈ early b (reqGroup C L R tag a g)) :
    tag i = g.1 ∧ (L i = g.2.1 ∨ R i = g.2.1) := by
  have eq := (mem_filter.mp (mem_filter.mp hi).1).2.2
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg (fun z => z.2.1) eq
  refine ⟨h1,?_⟩
  simp only [reqKey,charge] at h2
  split at h2
  · exact Or.inl h2
  · exact Or.inr h2

theorem request_card (a b : ℕ) (g : ReqKey v q)
    (matchidx : ∀ i j, tag i = tag j → idx i = idx j → i = j)
    (hs : b ≤ (reqGroup C L R tag a g).card) :
    (requestEdges C L R tag idx a b g).card = b := by
  unfold requestEdges
  rw [card_image_iff.mpr,early_card b _ hs]
  intro i hi j hj
  exact matchidx i j ((member_charged C L R tag hi).1.trans
    (member_charged C L R tag hj).1.symm)

theorem request_degree (a b : ℕ) (g : ReqKey v q)
    (proj : IndexPair n → Fin n) (hl : lightAt tag L idx proj r)
    (hr : lightAt tag R idx proj r) (j : Fin n) :
    ((requestEdges C L R tag idx a b g).filter (fun e => proj e = j)).card ≤ 2*r := by
  let A := crossInstances tag L idx proj g.1 g.2.1 j
  let B := crossInstances tag R idx proj g.1 g.2.1 j
  have hsub : (requestEdges C L R tag idx a b g).filter (fun e => proj e = j) ⊆
      (A ∪ B).image idx := by
    intro z hz
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,hv⟩ := member_charged C L R tag hi
    refine mem_image.mpr ⟨i,mem_union.mpr ?_,rfl⟩
    exact hv.imp (fun h => mem_filter.mpr ⟨mem_univ _,ht,h,hj⟩)
      (fun h => mem_filter.mpr ⟨mem_univ _,ht,h,hj⟩)
  rw [two_mul]
  exact (card_le_card hsub).trans (card_image_le.trans ((card_union_le A B).trans
    (Nat.add_le_add (light_count hl _ _ _) (light_count hr _ _ _))))

end XYSort
end

-- Solutions.RequestComponents
section
namespace XYSort
variable {v M T : ℕ} (L R : Fin M → Fin v) (fire : Fin T → Fin M → Prop)
/-- Two vertices agree on every assignment constant across previously fired edges. -/
def joinedBy (r : ℕ) (i : Fin M) (u w : Fin v) : Prop :=
  ∀ f : Fin v → Fin v,
    (∀ t : Fin T, t.val < r → ∀ j ≤ i, fire t j → f (L j) = f (R j)) → f u = f w

private theorem rep_exists (r : ℕ) (i : Fin M) (u : Fin v) :
    ∃ w, joinedBy L R fire r i u w := ⟨u,fun _ _ => rfl⟩

/-- Pick one representative for each component. Its label depends only on the component. -/
noncomputable def reqC (r : ℕ) (i : Fin M) (u : Fin v) : Fin v :=
  Classical.choose (rep_exists L R fire r i u)

theorem reqC_eq_iff (r : ℕ) (i : Fin M) (u w : Fin v) :
    reqC L R fire r i u = reqC L R fire r i w ↔ ∀ f : Fin v → Fin v,
      (∀ t : Fin T, t.val < r → ∀ j ≤ i, fire t j → f (L j) = f (R j)) → f u = f w := by
  constructor
  · intro e f hf
    have hu : f u = f (reqC L R fire r i u) :=
      Classical.choose_spec (rep_exists L R fire r i u) f hf
    have hw : f w = f (reqC L R fire r i w) :=
      Classical.choose_spec (rep_exists L R fire r i w) f hf
    rw [hu,hw,e]
  · intro h
    have eq : joinedBy L R fire r i u = joinedBy L R fire r i w := by
      funext z
      apply propext
      exact ⟨fun a f hf => (h f hf).symm.trans (a f hf),
             fun a f hf => (h f hf).trans (a f hf)⟩
    unfold reqC
    congr 1

theorem reqC_round (r : ℕ) (i : Fin M) (u w : Fin v) :
    reqC L R fire r i u = reqC L R fire r i w →
    reqC L R fire (r+1) i u = reqC L R fire (r+1) i w := by
  rw [reqC_eq_iff,reqC_eq_iff]
  exact fun h f hf => h f fun t ht => hf t (Nat.lt_succ_of_lt ht)

theorem reqC_time (r : ℕ) (i j : Fin M) (hle : i ≤ j) (u w : Fin v) :
    reqC L R fire r i u = reqC L R fire r i w →
    reqC L R fire r j u = reqC L R fire r j w := by
  rw [reqC_eq_iff,reqC_eq_iff]
  exact fun h f hf => h f fun t ht k hk => hf t ht k (hk.trans hle)

theorem reqC_fire (t : Fin T) (i : Fin M) (hf : fire t i) :
    reqC L R fire (t.val+1) i (L i) = reqC L R fire (t.val+1) i (R i) := by
  rw [reqC_eq_iff]
  exact fun _ h => h t (Nat.lt_succ_self _) i le_rfl hf

theorem reqC_congr (fire' : Fin T → Fin M → Prop) (r : ℕ)
    (same : ∀ t : Fin T, t.val < r → ∀ i, fire t i ↔ fire' t i) :
    reqC L R fire r = reqC L R fire' r := by
  funext i u
  have eq : joinedBy L R fire r i u = joinedBy L R fire' r i u := by
    funext z
    apply propext
    exact ⟨fun h f hf => h f fun t ht j hj hj' => hf t ht j hj ((same t ht j).mp hj'),
           fun h f hf => h f fun t ht j hj hj' => hf t ht j hj ((same t ht j).mpr hj')⟩
  unfold reqC
  congr 1

end XYSort
end

-- Solutions.Adaptive
section
namespace XYSort
open Finset
variable {T : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
/-- A test may depend arbitrarily on earlier rounds. Exchanging its current
coordinate with a fresh symbol leaves the bad set unchanged. -/
theorem adaptive_bound (Bad : Fin T → (Fin T → Ω) → Finset Ω) (ε : ℝ)
    (past : ∀ t x y, (∀ i, i < t → x i = y i) → Bad t x = Bad t y)
    (bound : ∀ t x, ((Bad t x).card : ℝ) ≤ ε * Fintype.card Ω) :
    ((univ.filter (fun x : Fin T → Ω => ∃ t, x t ∈ Bad t x)).card : ℝ) ≤
      (T:ℝ)*ε*Fintype.card (Fin T → Ω) := by
  let B := fun t : Fin T => univ.filter (fun x : Fin T → Ω => x t ∈ Bad t x)
  have one (t : Fin T) : ((B t).card : ℝ) ≤ ε * Fintype.card (Fin T → Ω) := by
    let swap : ((Fin T → Ω) × Ω) → (Fin T → Ω) × Ω :=
      fun z => (Function.update z.1 t z.2, z.1 t)
    have inv : ∀ z, swap (swap z) = z := by
      rintro ⟨x,u⟩
      simp [swap]
    let f := fun z : (Fin T → Ω) × Ω => if z.1 t ∈ Bad t z.1 then (1:ℝ) else 0
    have eq : ∑ z, f z = ∑ z, f (swap z) := by
      exact sum_bij' (fun z _ => swap z) (fun z _ => swap z)
        (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
        (fun z _ => inv z) (fun z _ => inv z) (fun z _ => by rw [inv])
    have same (x : Fin T → Ω) (u : Ω) :
        Bad t (Function.update x t u) = Bad t x :=
      past _ _ _ (fun i hi => Function.update_of_ne hi.ne _ _)
    have lhs : ∑ z, f z = (Fintype.card Ω:ℝ) * (B t).card := by
      rw [Fintype.sum_prod_type]
      rw [sum_comm]
      simp [f,B]
    have rhs : (∑ z, f (swap z)) = ∑ x, ((Bad t x).card : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [f,swap,same]
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < Fintype.card Ω by exact_mod_cast Fintype.card_pos)).mp
    rw [← lhs,eq,rhs]
    calc
      _ ≤ ∑ _x : Fin T → Ω, ε * (Fintype.card Ω:ℝ) := sum_le_sum (fun x _ => bound t x)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
  have sub : univ.filter (fun x : Fin T → Ω => ∃ t, x t ∈ Bad t x) ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨t,h⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  calc
    _ ≤ ((∑ t, (B t).card : ℕ):ℝ) := Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _t : Fin T, ε * Fintype.card (Fin T → Ω) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun t _ => one t
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end XYSort
end

-- Solutions.AdaptiveGroups
section
namespace XYSort
open Finset
variable {T : ℕ} {Ω G : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype G]
/-- A union bound for a fixed index set of groups. Both membership of the
groups and the test for a hit may be chosen using all past observations. -/
theorem adaptive_groups (Bad : Fin T → (Fin T → Ω) → G → Finset Ω) (ε : ℝ)
    (past : ∀ t x y, (∀ i, i < t → x i = y i) → Bad t x = Bad t y)
    (bound : ∀ t x g, ((Bad t x g).card : ℝ) ≤ ε * Fintype.card Ω) :
    ((univ.filter (fun x : Fin T → Ω => ∃ t g, x t ∈ Bad t x g)).card : ℝ) ≤
      (T:ℝ)*(Fintype.card G*ε)*Fintype.card (Fin T → Ω) := by
  let B := fun t x => univ.biUnion (Bad t x)
  have stable (t : Fin T) (x y : Fin T → Ω) (h : ∀ i, i < t → x i = y i) :
      B t x = B t y := congrArg (univ.biUnion ·) (past t x y h)
  have small (t : Fin T) (x : Fin T → Ω) :
      ((B t x).card : ℝ) ≤ Fintype.card G * ε * Fintype.card Ω := by
    calc
      _ ≤ ((∑ g, (Bad t x g).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _g : G, ε * Fintype.card Ω := by
        rw [Nat.cast_sum]
        exact sum_le_sum (fun g _ => bound t x g)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  simpa [B] using adaptive_bound B (Fintype.card G * ε) stable small

end XYSort
end

-- Solutions.AdaptiveHit
section
namespace XYSort
open Finset
theorem adaptive_hit {n d ℓ T b r : ℕ} [NeZero d] {K : Type} [Fintype K]
    (G : Fin T → (Fin T → Fin ℓ → SubsetTape n d) → K → Finset (Fin n × Fin n))
    (past : ∀ t x y, (∀ i, i < t → x i = y i) → G t x = G t y)
    (hb : 0 < b)
    (hl : ∀ t x g, (G t x g).card = b → ∀ i, ((G t x g).filter (fun e => e.1 = i)).card ≤ 2*r)
    (hr : ∀ t x g, (G t x g).card = b → ∀ i, ((G t x g).filter (fun e => e.2 = i)).card ≤ 2*r) :
    ((univ.filter (fun x : Fin T → Fin ℓ → SubsetTape n d =>
      ∃ t g, (G t x g).card = b ∧ ∀ i, noHit (G t x g) (x t i))).card : ℝ) ≤
      (T:ℝ) * (Fintype.card K * (((d:ℝ)^2 + 4*r*d) / b)^ℓ) *
        Fintype.card (Fin T → Fin ℓ → SubsetTape n d) := by
  let B := fun E : Finset (Fin n × Fin n) =>
    univ.filter (fun y : Fin ℓ → SubsetTape n d => E.card = b ∧ ∀ i, noHit E (y i))
  let Bad := fun t x g => B (G t x g)
  have he (x : Fin T → Fin ℓ → SubsetTape n d) (t : Fin T) (g : K) :
      ((G t x g).card = b ∧ ∀ i, noHit (G t x g) (x t i)) ↔ x t ∈ Bad t x g := by simp [Bad,B]
  simp_rw [he]
  refine adaptive_groups Bad _ ?_ ?_
  · intro t x y h
    simp only [Bad, past t x y h]
  intro t x g
  by_cases h : (G t x g).card = b
  · have hp : 0 < (Fintype.card (Fin ℓ → SubsetTape n d) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have bound := hit_bound_repeated (d := d) (G t x g) (h.symm ▸ hb)
      (hl t x g h) (hr t x g h) ℓ
    rw [h] at bound
    simpa only [Bad,B,h,true_and] using (div_le_iff₀ hp).mp bound
  · have empty : Bad t x g = ∅ := by simp [Bad,B,h]
    rw [empty,card_empty,Nat.cast_zero]
    positivity

end XYSort
end

-- Solutions.LightGrowth
section
namespace XYSort
open Finset
variable {M n v q r b T ℓ d : ℕ} [NeZero d]
noncomputable def unjoined (L R : Fin M → Fin v) (idx : Fin M → IndexPair n)
    (X : LightTape n d T ℓ) :=
  univ.filter fun i => reqC L R (fires idx X) T i (L i) ≠ reqC L R (fires idx X) T i (R i)

/-- One set of shared random subsets serves every matching and direction. The graph
at round t is the graph on requests with a witness in a strictly earlier round. -/
theorem light_growth (L R : Fin M → Fin v) (tag : Fin M → Fin q) (idx : Fin M → IndexPair n)
    (hl : Light tag L R idx r)
    (matchidx : ∀ i j, tag i = tag j → idx i = idx j → i = j)
    (hT : 2 * Nat.log 2 v < T) (hb : 0 < b) :
    ∃ B : Finset (LightTape n d T ℓ),
      (B.card : ℝ) ≤ (T:ℝ) * (((q*v*(Nat.log 2 v + 1):ℕ):ℝ) *
        (((d:ℝ)^2 + 4*r*d)/b)^ℓ) * Fintype.card (LightTape n d T ℓ) ∧
      ∀ X ∉ B, (unjoined L R idx X).card ≤ T * (q*v*(Nat.log 2 v + 1)*b) := by
  classical
  let K := ↥(reqKeys v q)
  let C := fun X : LightTape n d T ℓ => reqC L R (fires idx X)
  let G := fun (t : Fin T) X (g : K) => requestEdges (C X) L R tag idx t.val b g.val
  have past : ∀ t x y, (∀ i, i < t → x i = y i) → G t x = G t y := by
    intro t x y eq
    have he : C x t.val = C y t.val := by
      apply reqC_congr
      intro i hi j
      simp only [fires,eq i hi]
    funext g
    simp only [G,requestEdges,reqGroup,he]
  have h := adaptive_hit (r := r) G past hb
    (fun t x g _ => request_degree (C x) L R tag idx t.val b g.val Prod.fst hl.1 hl.2.1)
    (fun t x g _ => request_degree (C x) L R tag idx t.val b g.val Prod.snd hl.2.2.1 hl.2.2.2)
  have hK : Fintype.card K = q*v*(Nat.log 2 v+1) := by
    apply (Fintype.card_coe (reqKeys v q)).trans
    simp [reqKeys,card_product,mul_assoc]
  rw [hK] at h
  refine ⟨_, h, ?_⟩
  intro X hgood
  apply growth_bound (C X) L R tag (fun t _ => reqC_round _ _ _ t)
    (fun t _ => reqC_time _ _ _ t) hT
  intro a ha g hg hs
  by_contra no
  apply hgood
  refine mem_filter.mpr ⟨mem_univ _,⟨a,ha⟩,⟨g,hg⟩,request_card (C X) L R tag idx a b g matchidx hs,?_⟩
  intro j e he both
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact no ⟨i,hi,reqC_fire L R (fires idx X) ⟨a,ha⟩ i ⟨j,both⟩⟩

end XYSort
end

-- Solutions.AdaptiveNumeric
section
namespace XYSort
open Filter
theorem adaptive_numeric {n d b r H T G : ℕ} (hn : 0 < n) (hH : 2^18 ≤ H)
    (hd : d^2*H^4 ≤ n) (hr : r^2 ≤ 4*n) (hb : n ≤ b*H) (hg : T*G ≤ n^5) :
    (T:ℝ) * ((G:ℝ) * (((d:ℝ)^2 + 4*r*d)/b)^(ell n)) ≤ 1/(n:ℝ)^9 := by
  have Hp : 0 < H := by omega
  have bp : 0 < b := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hn hb)
  have h1 : d^2*H^2 ≤ n := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Hp (by decide))).trans hd
  have h2 : r*d*H^2 ≤ 2*n := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    calc
      _ = r^2*(d^2*H^4) := by ring
      _ ≤ (4*n)*n := Nat.mul_le_mul hr hd
      _ = _ := by ring
  have h3 : (d^2+4*r*d)*H^2 ≤ 9*(b*H) := by
    nlinarith only [h1,h2,hb]
  have h4 : (d^2+4*r*d)*2^14 ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ Hp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 9 by decide)
    calc
      _ = (d^2+4*r*d)*H*(9*2^14) := by ring
      _ ≤ (d^2+4*r*d)*H*H := Nat.mul_le_mul_left _ (by omega)
      _ = (d^2+4*r*d)*H^2 := by ring
      _ ≤ 9*(b*H) := h3
      _ = _ := by ring
  have hp : ((d:ℝ)^2 + 4*r*d)/b ≤ 1/(2:ℝ)^14 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h4
  have he : (n:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast (show n ≤ 2^(ell n) from (by omega : n ≤ 2*n).trans
      (Nat.le_pow_clog (by decide) _))
  have p : (((d:ℝ)^2 + 4*r*d)/b)^(ell n) ≤ 1/(n:ℝ)^14 := by
    calc
      _ ≤ (1/(2:ℝ)^14)^ell n := pow_le_pow_left₀ (by positivity) hp _
      _ = 1/((2:ℝ)^ell n)^14 := by rw [div_pow,one_pow,← pow_mul,mul_comm, pow_mul]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) he _)
  rw [← mul_assoc]
  calc
    _ ≤ (n:ℝ)^5 * (1/(n:ℝ)^14) := mul_le_mul (by exact_mod_cast hg) p (by positivity) (by positivity)
    _ = _ := by field_simp

theorem adaptive_numeric_eventually_of_pow (p : ℕ) (hp : p ≠ 0) : ∀ᶠ n : ℕ in atTop, ∀ d b r H T G : ℕ,
    n ≤ H^p → d^2*H^4 ≤ n → r^2 ≤ 4*n → n ≤ b*H → T*G ≤ n^5 →
    (T:ℝ) * ((G:ℝ) * (((d:ℝ)^2 + 4*r*d)/b)^(ell n)) ≤ 1/(n:ℝ)^9 := by
  filter_upwards [eventually_ge_atTop ((2^18:ℕ)^p)] with n hn
  intro d b r H T G hH
  apply adaptive_numeric (lt_of_lt_of_le (Nat.pow_pos (Nat.pow_pos (show 0 < 2 by decide))) hn)
  exact (Nat.pow_le_pow_iff_left hp).mp (hn.trans hH)

theorem adaptive_numeric_eventually : ∀ᶠ n : ℕ in atTop, ∀ d b r H T G : ℕ,
    n ≤ H^1000 → d^2*H^4 ≤ n → r^2 ≤ 4*n → n ≤ b*H → T*G ≤ n^5 →
    (T:ℝ) * ((G:ℝ) * (((d:ℝ)^2 + 4*r*d)/b)^(ell n)) ≤ 1/(n:ℝ)^9  := adaptive_numeric_eventually_of_pow 1000 (by decide)

end XYSort
end

-- Solutions.RoundBudget
section
namespace XYSort
theorem clog_four (n : ℕ) : Nat.clog 2 (4*n) ≤ ell n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  omega

theorem round_budget {n q : ℕ} (hn : 32 ≤ n) (hq : q ≤ n) :
    (2 * Nat.clog 2 (4*n) + 1) * (q*(4*n)*(Nat.log 2 (4*n)+1)) ≤ n^5 := by
  have pow : ∀ k : ℕ, 1 ≤ k → 2*k ≤ 2^k := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have h : ell n ≤ n := Nat.clog_le_of_le_pow (pow n (by omega))
  have hc := clog_four n
  have hl := Nat.log_le_clog 2 (4*n)
  have ht : 2 * Nat.clog 2 (4*n) + 1 ≤ 3*n := by omega
  have ha : Nat.log 2 (4*n)+1 ≤ 2*n := by omega
  calc
    _ ≤ (3*n) * (n * (4*n) * (2*n)) := Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul_right _ hq) ha)
    _ = 24*n^4 := by ring
    _ ≤ n*n^4 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem round_exception {n q H b : ℕ} (hn : 0 < n) (hH : 0 < H) (hb : b*H ≤ 2*n) :
    (2 * Nat.clog 2 (4*n) + 1) * (q*(4*n)*(Nat.log 2 (4*n)+1)*b) ≤
    120 * q * (ell n)^2 * n^2 / H := by
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl := Nat.log_le_clog 2 (4*n)
  have ht : 2 * Nat.clog 2 (4*n) + 1 ≤ 5*ell n := by omega
  have ha : Nat.log 2 (4*n)+1 ≤ 3*ell n := by omega
  apply (Nat.le_div_iff_mul_le hH).mpr
  rw [mul_assoc, mul_assoc _ b H]
  calc
    _ ≤ (5 * ell n) * (q*(4*n)*(3*ell n)*(2*n)) :=
      Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
    _ = _ := by ring

theorem round_ceil {n q H : ℕ} (hn : 0 < n) (hH : 0 < H) (hle : H ≤ n) :
    (2 * Nat.clog 2 (4*n) + 1) * (q*(4*n)*(Nat.log 2 (4*n)+1)*((n+H-1)/H)) ≤
    120 * q * (ell n)^2 * n^2 / H := by
  apply round_exception hn hH
  exact (Nat.div_mul_le_self _ _).trans (by omega)

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
theorem lightDen_range {n H : ℕ} (hH : 0 < H) (h : H^4 ≤ n) :
    (lightDen n H)^2 * H^4 ≤ n ∧ n < 4 * (lightDen n H)^2 * H^4 := by
  have hp : 0 < H^4 := by positivity
  have hq : 0 < n / H^4 := Nat.div_pos h hp
  have eq : (lightDen n H)^2 = 4^Nat.log 4 (n / H^4) := by
    unfold lightDen
    rw [← pow_mul,mul_comm,pow_mul]
    rfl
  rw [eq]
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 4 hq.ne')
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n / H^4)
    rw [pow_succ 4, mul_comm _ 4] at hlt
    exact lt_of_not_ge (fun he => hlt.not_ge ((Nat.le_div_iff_mul_le hp).mpr he))

theorem lightR_range {n : ℕ} (hn : 0 < n) : n ≤ (lightR n)^2 ∧
    (lightR n - 1)^2 < n ∧ (lightR n)^2 ≤ 4*n := by
  have hu := Nat.lt_succ_sqrt' (n-1)
  rw [Nat.succ_eq_add_one] at hu
  have hl := Nat.sqrt_le' (n-1)
  unfold lightR
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · nlinarith [Nat.sub_add_cancel hn, Nat.zero_le ((n-1).sqrt),
      Nat.mul_self_le_mul_self (show (n-1).sqrt ≤ (n-1).sqrt + 1 by omega)]

end XYSort
end

-- Solutions.LightRoot
section
namespace XYSort
theorem rootCeil_bounds {n p : ℕ} (hn : 16 ≤ n) (hp : 8 ≤ p) :
    0 < rootCeil n p ∧ n ≤ (rootCeil n p)^p ∧
    (rootCeil n p - 1)^p < n ∧ (rootCeil n p)^4 ≤ n := by
  have hs : n ≤ (rootCeil n p)^p := by
    have h : n ≤ (rootCeil n p)^(p-1+1) := Nat.find_spec (root_ex n (p-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h
  have hr : 0 < rootCeil n p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (show p ≠ 0 by omega)] at hs
    omega
  have hl : (rootCeil n p - 1)^p < n := by
    have h := Nat.find_min (root_ex n (p-1)) (show rootCeil n p - 1 < rootCeil n p by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact lt_of_not_ge h
  refine ⟨hr,hs,hl,?_⟩
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 4).trans hn
  · have e : 2 ≤ rootCeil n p - 1 := by omega
    calc
      _ ≤ (2*(rootCeil n p - 1))^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
      _ = (rootCeil n p - 1)^8 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans hl.le

end XYSort
end

-- Solutions.Indegree
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem single_upper_moment (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp ((if p w then 1 else 0 : ℝ)/2)) ≤
    Real.exp (((univ.filter p).card : ℝ) / Fintype.card Ω) * Fintype.card Ω := by
  have h1 : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at h
    have h' : 1/2 ≤ (Real.exp (1/2))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num : (0:ℝ) < 1/2) (Real.exp_pos _)] at h'
    simpa using h'
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 + (if p w then 1 else 0 : ℝ)) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (((univ.filter p).card : ℝ) / Fintype.card Ω + 1) * Fintype.card Ω := by
      rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem comparison_upper_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : (∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) ≤ μ) :
    ((univ.filter (fun x : Fin s → Ω => k ≤ (univ.filter (fun i => bad i (x i))).card)).card : ℝ) ≤
      Real.exp (μ - (k:ℝ)/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => k ≤ S x)
  let f := fun i w => Real.exp ((if bad i w then 1 else 0 : ℝ)/2)
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp ((S x : ℝ)/2) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum]
    simp_rw [div_eq_mul_inv, ← sum_mul, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp ((S x : ℝ)/2)) ≤
      Real.exp μ * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (q i) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_upper_moment (bad i)
      _ = Real.exp (∑ i, q i) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hμ) (Nat.cast_nonneg _)
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp (-(k:ℝ)/2) * Real.exp ((S x : ℝ)/2) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h : (k:ℝ) ≤ S x := Nat.cast_le.mpr (mem_filter.mp hx).2
      linarith
    _ ≤ ∑ x : Fin s → Ω, Real.exp (-(k:ℝ)/2) * Real.exp ((S x : ℝ)/2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [sub_eq_add_neg, add_comm μ, ← mul_sum, Real.exp_add, mul_assoc, neg_div]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

end XYSort
end

-- Solutions.SubsetVolume
section
namespace XYSort
open Finset
variable {n d T ℓ : ℕ} [NeZero d]
private abbrev Coord (T ℓ n : ℕ) := Fin T × Fin ℓ × Bool × Fin n

private def tapeEquiv (n d T ℓ : ℕ) :
    (Fin T → Fin ℓ → SubsetTape n d) ≃ (Coord T ℓ n → Fin d) where
  toFun x z := if z.2.2.1 then (x z.1 z.2.1).2 z.2.2.2 else (x z.1 z.2.1).1 z.2.2.2
  invFun y t i := (fun j => y (t,i,false,j),fun j => y (t,i,true,j))
  left_inv x := rfl
  right_inv y := by
    funext z
    rcases z with ⟨t,i,b,j⟩
    cases b <;> rfl

private noncomputable def flatten (n d T ℓ : ℕ) :
    (Fin T → Fin ℓ → SubsetTape n d) ≃ (Fin (Fintype.card (Coord T ℓ n)) → Fin d) :=
  (tapeEquiv n d T ℓ).trans ((Fintype.equivFin (Coord T ℓ n)).arrowCongr (Equiv.refl (Fin d)))

private theorem count_flat (x : Fin T → Fin ℓ → SubsetTape n d) :
    selection_size x =
    (univ.filter fun i => flatten n d T ℓ x i = 0).card := by
  rw [card_filter]
  rw [← Equiv.sum_comp (Fintype.equivFin (Coord T ℓ n))]
  simp only [flatten, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  simp only [Coord, Fintype.sum_prod_type, Fintype.sum_bool, tapeEquiv, Equiv.coe_fn_mk,
    Bool.false_eq_true, if_false, if_true,selection_size,sampleSize,card_filter]
  simp [add_comm]

theorem selection_tail (n d T ℓ k : ℕ) [NeZero d] :
    ((univ.filter (fun x : Fin T → Fin ℓ → SubsetTape n d => k ≤ selection_size x)).card : ℝ) ≤
      Real.exp (2*(T:ℝ)*ℓ*n/d - (k:ℝ)/2) * Fintype.card (Fin T → Fin ℓ → SubsetTape n d) := by
  let s := Fintype.card (Coord T ℓ n)
  let test := fun (_ : Fin s) (j : Fin d) => j = 0
  have mean : (∑ i : Fin s, ((univ.filter (test i)).card:ℝ) / Fintype.card (Fin d)) ≤
      2*(T:ℝ)*ℓ*n/d := by
    have one (i : Fin s) : univ.filter (test i) = {0} := by ext j; simp [test]
    simp [one,s,Coord,Fintype.card_prod]
    exact le_of_eq (by ring)
  have h := comparison_upper_tail test k _ mean
  let e := flatten n d T ℓ
  have eq : (univ.filter (fun x : Fin T → Fin ℓ → SubsetTape n d => k ≤ selection_size x)).card =
      (univ.filter (fun y : Fin s → Fin d => k ≤ (univ.filter fun i => test i (y i)).card)).card := by
    rw [card_filter,card_filter,← Equiv.sum_comp e]
    simp_rw [count_flat,test,e]
    congr!
  rw [eq,Fintype.card_congr e]
  exact h

theorem selection_bound {r H : ℕ} (hn : 0 < n) (hT : 0 < T)
    (hH : 0 < H) (hr : n ≤ r^2) (hd : n ≤ 4*d^2*H^4) :
    ((univ.filter (fun x : Fin T → Fin (ell n) → SubsetTape n d =>
      32*T*ell n*r*H^2 ≤ selection_size x)).card : ℝ) ≤
      1/(n:ℝ)^10 * Fintype.card (Fin T → Fin (ell n) → SubsetTape n d) := by
  apply (selection_tail n d T (ell n) _).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have nr : n ≤ 2*r*d*H^2 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    calc
      _ = n*n := by ring
      _ ≤ r^2 * (4*d^2*H^4) := Nat.mul_le_mul hr hd
      _ = _ := by ring
  have nr' : (n:ℝ) ≤ 2*r*d*H^2 := by exact_mod_cast nr
  have dn : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have vol : 2*(T:ℝ)*ell n*n/d ≤ 4*T*ell n*r*H^2 := by
    rw [div_le_iff₀ dn]
    linarith only [mul_le_mul_of_nonneg_left nr' (show 0 ≤ 2*(T:ℝ)*ell n by positivity)]
  have pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr; omega)
  have lower : ell n ≤ T*ell n*r*H^2 := by
    calc
      _ ≤ T*ell n := Nat.le_mul_of_pos_left _ hT
      _ ≤ T*ell n*r := Nat.le_mul_of_pos_right _ pos
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have lower' : (ell n : ℝ) ≤ T*(ell n : ℝ)*r*H^2 := by exact_mod_cast lower
  have hn' : (n:ℝ) ≤ 2^ell n := by
    exact_mod_cast ((show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _))
  have logb : Real.log (n:ℝ) ≤ ell n := by
    apply (Real.log_le_log (by positivity) hn').trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2
  rw [one_div,← Real.exp_log (pow_pos (show (0:ℝ)<n by positivity) 10),← Real.exp_neg,
    Real.exp_le_exp,Real.log_pow]
  push_cast
  linarith only [vol,lower',logb,Nat.cast_nonneg (α := ℝ) (ell n)]

end XYSort
end

-- Solutions.LightRounds
section
namespace XYSort
open Finset Filter
private theorem ceil_spec {n H : ℕ} (hn : 0 < n) (hH : 0 < H) :
    0 < (n+H-1)/H ∧ n ≤ (n+H-1)/H*H := by
  have rem := Nat.mod_lt (n+H-1) hH
  have eq := Nat.mod_add_div (n+H-1) H
  rw [Nat.mul_comm H] at eq
  exact ⟨Nat.div_pos (by omega) hH,by omega⟩

theorem light_rounds :
    ∀ᶠ n : ℕ in atTop, ∀ M q : ℕ, q ≤ n →
      ∀ (L R : Fin M → Fin (4*n)) (tag : Fin M → Fin q) (idx : Fin M → IndexPair n),
      Light tag L R idx (lightR n) →
      (∀ i j, tag i = tag j → idx i = idx j → i = j) →
      ∃ B : Finset (RoundTape n),
        (B.card : ℝ) ≤ 1/(n:ℝ)^9 * Fintype.card (RoundTape n) ∧
        ∀ X ∉ B, (unjoined L R idx X).card ≤ groupLoss n q := by
  filter_upwards [eventually_ge_atTop 32, adaptive_numeric_eventually] with n hn hnum
  intro M q hq L R tag idx hl hidx
  have np : 0 < n := by omega
  obtain ⟨hH,hnH,_,h4⟩ := rootCeil_bounds (p := 1000) (n := n) (by omega) (by decide)
  change 0 < Hpar n at hH
  change (Hpar n)^4 ≤ n at h4
  change n ≤ (Hpar n)^1000 at hnH
  have le : Hpar n ≤ n := le_trans (by simpa using Nat.pow_le_pow_right hH (by decide : 1 ≤ 4)) h4
  have hd := (lightDen_range hH h4).1
  have hr := (lightR_range np).2.2
  obtain ⟨hb,hb'⟩ := ceil_spec np hH
  have ht : 2 * Nat.log 2 (4*n) < roundCount n :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.log_le_clog _ _))
  obtain ⟨B,prob,good⟩ := light_growth (d := lightDen n (Hpar n)) (ℓ := ell n)
    L R tag idx hl hidx ht hb
  have nr := hnum _ _ _ (Hpar n) _ _ hnH hd hr hb' (round_budget hn hq)
  exact ⟨B,prob.trans (mul_le_mul_of_nonneg_right nr (Nat.cast_nonneg _)),
    fun X hx => (good X hx).trans (round_ceil np hH le)⟩

theorem round_volume {n : ℕ} (hn : 16 ≤ n) :
    ((univ.filter (fun X : RoundTape n =>
      32*roundCount n*ell n*lightR n*(Hpar n)^2 ≤ selection_size X)).card : ℝ) ≤
      1/(n:ℝ)^10 * Fintype.card (RoundTape n) := by
  obtain ⟨hH,_,_,h4⟩ := rootCeil_bounds (p := 1000) hn (by decide)
  have np : 0 < n := by omega
  exact selection_bound np (Nat.succ_pos _) hH (lightR_range np).1 (lightDen_range hH h4).2.le

end XYSort
end

-- Solutions.Repeated
section
namespace XYSort
open Finset
variable {V : Type} {r T : ℕ}
noncomputable def freshCount (R : ℕ → Setoid V) (E : ℕ → Fin r → V × V) (T : ℕ) : ℕ := by
  classical
  exact ((range T).filter (fun t => FreshBatch (R t) (E t))).card

variable [Fintype V]
private noncomputable def blockOf_xyRepeated (R : Setoid V) (v : V) : Finset V := by
  classical
  exact univ.filter (R.r v)

private theorem inBlock (R : Setoid V) (v x : V) :
    x ∈ blockOf_xyRepeated R v ↔ R.r v x := by
  classical
  simp [blockOf_xyRepeated]

private noncomputable def depthOf (R : Setoid V) (v : V) : ℕ :=
  Nat.log 2 (blockOf_xyRepeated R v).card

private noncomputable def gain (R S : Setoid V) (v : V) : ℕ :=
  depthOf S v - depthOf R v

private theorem depth_mono {R S : Setoid V} (grow : R ≤ S) (v : V) :
    depthOf R v ≤ depthOf S v := by
  apply Nat.log_monotone
  apply card_le_card
  exact fun x hx => (inBlock S v x).mpr (grow ((inBlock R v x).mp hx))

variable [DecidableEq V]
private theorem mark_small {R S : Setoid V} (grow : R ≤ S) (v w : V)
    (apart : ¬ R.r v w) (join : S.r v w)
    (small : (blockOf_xyRepeated R v).card ≤ (blockOf_xyRepeated R w).card) :
    1 ≤ gain R S v := by
  have hd : Disjoint (blockOf_xyRepeated R v) (blockOf_xyRepeated R w) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact apart (R.iseqv.trans ((inBlock R v x).mp hx)
      (R.iseqv.symm ((inBlock R w x).mp hy)))
  have hsub : blockOf_xyRepeated R v ∪ blockOf_xyRepeated R w ⊆ blockOf_xyRepeated S v := by
    intro x hx
    apply (inBlock S v x).mpr
    rcases mem_union.mp hx with hv | hw
    · exact grow ((inBlock R v x).mp hv)
    · exact S.iseqv.trans join (grow ((inBlock R w x).mp hw))
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd] at hc
  have hmul : (blockOf_xyRepeated R v).card * 2 ≤ (blockOf_xyRepeated S v).card := by omega
  have hp : 0 < (blockOf_xyRepeated R v).card :=
    card_pos.mpr ⟨v, (inBlock R v v).mpr (R.iseqv.refl v)⟩
  have hl := Nat.log_mono_right (b := 2) hmul
  rw [Nat.log_mul_base (by decide) hp.ne'] at hl
  unfold gain depthOf
  omega

private theorem regroup_gain (g : V → ℕ) (f : Fin r → V) :
    (∑ i, g (f i)) = ∑ v, (univ.filter (fun i => f i = v)).card * g v := by
  rw [← sum_fiberwise univ f (fun i => g (f i))]
  apply sum_congr rfl
  intro v _
  exact sum_const_nat (fun i hi => congrArg g (mem_filter.mp hi).2)

private theorem batch_step {R S : Setoid V} (grow : R ≤ S) (E : Fin r → V × V)
    (fresh : FreshBatch R E) (join : ∀ i, S.r (E i).1 (E i).2)
    (deg : ∀ v, (univ.filter (fun i => (E i).1 = v)).card +
      (univ.filter (fun i => (E i).2 = v)).card ≤ 2) :
    r ≤ 2 * ∑ v, gain R S v := by
  have step (i : Fin r) : 1 ≤ gain R S (E i).1 + gain R S (E i).2 := by
    rcases le_total (blockOf_xyRepeated R (E i).1).card (blockOf_xyRepeated R (E i).2).card with h | h
    · have := mark_small grow _ _ (fresh i) (join i) h
      omega
    · have := mark_small grow (E i).2 (E i).1 (fun he => fresh i (R.iseqv.symm he))
        (S.iseqv.symm (join i)) h
      omega
  calc
    r = ∑ _i : Fin r, (1 : ℕ) := by simp
    _ ≤ ∑ i, (gain R S (E i).1 + gain R S (E i).2) := sum_le_sum (fun i _ => step i)
    _ ≤ _ := by
      rw [sum_add_distrib, regroup_gain _ (fun i => (E i).1),
        regroup_gain _ (fun i => (E i).2), ← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro v _
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (deg v)

/-- Section 4.3. Every batch needing a new variable doubles the smaller
component at each edge. Each vertex receives at most two such charges in
one batch. The argument allows arbitrary additional mergers. -/
theorem repeated_bound (R : ℕ → Setoid V) (E : ℕ → Fin r → V × V)
    (grow : ∀ t < T, R t ≤ R (t+1))
    (join : ∀ t < T, FreshBatch (R t) (E t) → ∀ i, (R (t+1)).r (E t i).1 (E t i).2)
    (deg : ∀ t < T, ∀ v, (univ.filter (fun i => (E t i).1 = v)).card +
      (univ.filter (fun i => (E t i).2 = v)).card ≤ 2) :
    freshCount R E T * r ≤ 2 * Fintype.card V * Nat.log 2 (Fintype.card V) := by
  classical
  have prefixBound (u : ℕ) (hu : u ≤ T) :
      freshCount R E u * r ≤ 2 * ∑ v, depthOf (R u) v := by
    induction u with
    | zero => simp [freshCount]
    | succ u ih =>
      have lt : u < T := hu
      have hg := grow u lt
      have old := ih lt.le
      have eq : (∑ v, depthOf (R u) v) + (∑ v, gain (R u) (R (u+1)) v) =
          ∑ v, depthOf (R (u+1)) v := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ => Nat.add_sub_of_le (depth_mono hg v)
      by_cases fresh : FreshBatch (R u) (E u)
      · have step := batch_step hg _ fresh (join u lt fresh) (deg u lt)
        have inc : freshCount R E (u+1) = freshCount R E u + 1 := by
          simp [freshCount, range_add_one, filter_insert, fresh]
        rw [inc, Nat.succ_mul]
        omega
      · have same : freshCount R E (u+1) = freshCount R E u := by
          simp [freshCount, range_add_one, filter_insert, fresh]
        rw [same]
        omega
  apply (prefixBound T le_rfl).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _v : V, Nat.log 2 (Fintype.card V) :=
      sum_le_sum (fun v _ => Nat.log_mono_right (card_le_univ (blockOf_xyRepeated (R T) v)))
    _ = _ := by simp

end XYSort
namespace XYSort
open Finset
variable {n T r : ℕ} {V : Type} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V] in
private theorem complementary_inj (b : Bool) (P : Fin r → Fin n × Fin n)
    (distinct : Function.Injective P) (fixed : ∀ i j, pairCoord b (P i) = pairCoord b (P j))
    (label : Fin n → V) (injective : Function.Injective label) :
    Function.Injective (fun i => label (pairCoord (!b) (P i))) := by
  intro i j h
  apply distinct
  have h1 := fixed i j
  have h2 := injective h
  cases b <;> simp only [pairCoord, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
    if_true] at h1 h2
  · exact Prod.ext h2 h1
  · exact Prod.ext h1 h2

omit [Fintype V] in
private theorem once_per_endpoint (f : Fin r → V) (hi : Function.Injective f) (v : V) :
    (univ.filter fun i => f i = v).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi' j hj'
  exact hi ((mem_filter.mp hi').2.trans (mem_filter.mp hj').2.symm)

omit [Fintype V] in
theorem complement_degree (P Q : Fin r → Fin n × Fin n) (b c : Bool)
    (left right : Fin n → V) (hl : Function.Injective left) (hr : Function.Injective right)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hp : ∀ i j, pairCoord b (P i) = pairCoord b (P j))
    (hq : ∀ i j, pairCoord c (Q i) = pairCoord c (Q j)) (v : V) :
    let E := complementBatch P Q b c left right
    (univ.filter (fun i => (E i).1 = v)).card + (univ.filter (fun i => (E i).2 = v)).card ≤ 2 :=
  Nat.add_le_add (once_per_endpoint _ (complementary_inj b P hP hp left hl) v)
    (once_per_endpoint _ (complementary_inj c Q hQ hq right hr) v)

end XYSort
end

-- Solutions.LightComparisons
section
namespace XYSort
open Finset
variable {M n q r : ℕ}
def LightComparisons (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (r : ℕ) :=
  ∀ i b c, (univ.filter fun j => j ≤ i ∧ tag j = tag i ∧
    pairCoord b (P j) = pairCoord b (P i) ∧ pairCoord c (Q j) = pairCoord c (Q i)).card < r

theorem LightComparisons.swap {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
    (h : LightComparisons tag P Q r) : LightComparisons tag Q P r := by
  intro i b c
  refine lt_of_le_of_lt (card_le_card ?_) (h i c b)
  intro j hj
  obtain ⟨hj,hle,ht,hq,hp⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,hle,ht,hp,hq⟩

theorem LightComparisons.request {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
    (h : LightComparisons tag P Q r) (L R : Fin M → Fin (4*n))
    (hL : ∀ i j, L i = L j ↔ (Q i).1 = (Q j).1)
    (hR : ∀ i j, R i = R j ↔ (Q i).2 = (Q j).2) : Light tag L R P r := by
  have sub (b c : Bool) (V : Fin M → Fin (4*n))
      (hv : ∀ i j, V i = V j ↔ pairCoord c (Q i) = pairCoord c (Q j)) :
      lightAt tag V P (pairCoord b) r := by
    intro i
    refine lt_of_le_of_lt (card_le_card ?_) (h i b c)
    intro j hj
    obtain ⟨hj,hle⟩ := mem_filter.mp hj
    obtain ⟨hj,ht,hv',hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,hle,ht,hp,(hv j i).mp hv'⟩
  exact ⟨sub true true L hL,sub true false R hR,sub false true L hL,sub false false R hR⟩

/-- Passing to the chronological subsequence of light rows cannot increase
the number of preceding occurrences of any one of their four cross pairs. -/
theorem light_subsequence {m : ℕ} (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
    (e : Fin m → Fin M) (he : Monotone e) (hi : Function.Injective e)
    (hl : ∀ i b c, (univ.filter fun j => j ≤ e i ∧ tag j = tag (e i) ∧
       pairCoord b (P j) = pairCoord b (P (e i)) ∧
       pairCoord c (Q j) = pairCoord c (Q (e i))).card < r) :
    LightComparisons (tag ∘ e) (P ∘ e) (Q ∘ e) r := by
  intro i b c
  rw [← card_image_of_injective _ hi]
  refine lt_of_le_of_lt (card_le_card ?_) (hl i b c)
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  obtain ⟨_,hle,h⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_univ _,he hle,h⟩

end XYSort
end

-- Solutions.Signed
section
namespace XYSort.Signed
variable {n M : ℕ}
/-- Vertices are signed copies of positions in the X and Y lists.
A true sign means negative. A true list indicator means Y. -/
noncomputable def encode (n : ℕ) : Vertex n ≃ Fin (4*n) :=
  Fintype.equivOfCardEq (by simp [Vertex,Input,Fintype.card_prod]; omega)

theorem opp_inv : Function.Involutive (opp (n := n)) := by
  intro v
  simp [opp]

noncomputable def L (neg : Bool) (A : Fin M → IndexPair n) (i : Fin M) :=
  encode n (neg,false,(A i).1)

noncomputable def R (neg : Bool) (A : Fin M → IndexPair n) (i : Fin M) :=
  encode n (!neg,true,(A i).2)

theorem L_inj (neg : Bool) (A : Fin M → IndexPair n) (i j : Fin M) :
    L neg A i = L neg A j ↔ (A i).1 = (A j).1 := by simp [L]

theorem R_inj (neg : Bool) (A : Fin M → IndexPair n) (i j : Fin M) :
    R neg A i = R neg A j ↔ (A i).2 = (A j).2 := by simp [R]

end XYSort.Signed
end

-- Solutions.Claim42
section
namespace XYSort
open Finset Filter Signed
variable {n M q : ℕ}
noncomputable def lightExceptions (P Q : Fin M → IndexPair n) (X : RoundTape n) :=
  unjoined (L true Q) (R true Q) P X ∪ unjoined (L false P) (R false P) Q X

/-- The two match directions share all their randomness. Each exceptional
comparison is charged to one of the two unjoined requests. -/
theorem claim42 :
    ∀ᶠ n : ℕ in atTop, ∀ M q : ℕ, q ≤ n →
    ∀ (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n),
      LightComparisons tag P Q (lightR n) →
      (∀ i j, tag i = tag j → P i = P j → i = j) →
      (∀ i j, tag i = tag j → Q i = Q j → i = j) →
      ∃ B : Finset (RoundTape n),
        (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
        ∀ X ∉ B, selection_size X < volumeLimit n ∧
          (lightExceptions P Q X).card ≤ 2 * groupLoss n q := by
  classical
  filter_upwards [light_rounds,eventually_ge_atTop 16] with n rounds hn
  intro M q hq tag P Q hl hp hq'
  obtain ⟨A,hA,okA⟩ := rounds M q hq _ _ tag P
    (hl.request _ _ (L_inj true Q) (R_inj true Q)) hp
  obtain ⟨B,hB,okB⟩ := rounds M q hq _ _ tag Q
    (hl.swap.request _ _ (L_inj false P) (R_inj false P)) hq'
  let D := univ.filter (fun X : RoundTape n => volumeLimit n ≤ selection_size X)
  refine ⟨A ∪ B ∪ D,?_,?_⟩
  · apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    have bc : (D.card : ℝ) ≤ 1/(n:ℝ)^9 * Fintype.card (RoundTape n) := by
      apply (round_volume hn).trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn' (by decide))
    have h := (card_union_le (A ∪ B) D).trans (Nat.add_le_add_right (card_union_le A B) _)
    have bound := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_add,Nat.cast_add] at bound
    apply bound.trans
    apply (add_le_add (add_le_add hA hB) bc).trans
    exact le_of_eq (by ring)
  · intro X hx
    simp only [mem_union,not_or, D,mem_filter,mem_univ,true_and,not_le] at hx
    rw [two_mul]
    exact ⟨hx.2,(card_union_le _ _).trans (Nat.add_le_add (okA X hx.1.1) (okB X hx.1.2))⟩

end XYSort
end

-- Solutions.RequestForest
section
namespace XYSort
variable {v M T : ℕ} {V : Type}
variable (L R : Fin M → Fin v) (fire : Fin T → Fin M → Prop)
/-- Every map equal on the fired edges is constant on the resulting classes.
A two-valued separating map suffices to reduce arbitrary codomains to Fin v. -/
theorem reqC_respects {r : ℕ} {i : Fin M} {u w : Fin v}
    (h : reqC L R fire r i u = reqC L R fire r i w)
    (f : Fin v → V)
    (hf : ∀ t : Fin T, t.val < r → ∀ j ≤ i, fire t j → f (L j) = f (R j)) :
    f u = f w := by
  classical
  by_contra ne
  let g := fun a : V => if a = f u then u else w
  have eq := (reqC_eq_iff L R fire r i u w).mp h (g ∘ f)
    (fun t ht j hj fired => congrArg g (hf t ht j hj fired))
  have uw : u = w := by simpa [Function.comp_apply,g,Ne.symm ne] using eq
  exact ne (congrArg f uw)

variable (l r : ℕ → V) (cut : Fin M → ℕ)
theorem reqC_connected (map : Fin v → V) (hcut : Monotone cut)
    (hf : ∀ t i, fire t i → Forest.Connected l r (cut i) (map (L i)) (map (R i)))
    {i : Fin M} {u w : Fin v} (h : reqC L R fire T i u = reqC L R fire T i w) :
    Forest.Connected l r (cut i) (map u) (map w) := by
  intro f he
  apply reqC_respects L R fire h (f ∘ map)
  intro t _ j hj hit
  exact hf t j hit f (fun k hk => he k (hk.trans_le (hcut hj)))

/-- The signed copy of each fired edge is carried along as well. -/
theorem reqC_paired (map : Fin v → V) (opp : V → V) (inv : Function.Involutive opp)
    (hcut : Monotone cut)
    (hf : ∀ t i, fire t i → Forest.paired l r opp (cut i) (map (L i)) (opp (map (R i))))
    {i : Fin M} {u w : Fin v} (h : reqC L R fire T i u = reqC L R fire T i w) :
    Forest.paired l r opp (cut i) (map u) (opp (map w)) := by
  constructor
  · rw [inv]
    exact reqC_connected L R fire l r cut map hcut
      (fun t j hit => by simpa only [inv (map (R j))] using (hf t j hit).1) h
  · exact reqC_connected L R fire l r cut (opp ∘ map) hcut
      (fun t j hit f he => ((hf t j hit).2 f he).symm) h.symm

end XYSort
end

-- Solutions.SignedLabels
section
namespace XYSort.Signed
open Finset
variable {n M d T ℓ : ℕ} [NeZero d]
theorem selected_card (X : LightTape n d T ℓ) : (selected X).card ≤ selection_size X := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro t _
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem selected_of_fires (A : Fin M → IndexPair n) (X : LightTape n d T ℓ) (i : Fin M)
    (hf : ∃ t, fires A X t i) :
    (false,(A i).1) ∈ selected X ∧ (true,(A i).2) ∈ selected X := by
  obtain ⟨t,j,hx,hy⟩ := hf
  constructor
  · exact mem_biUnion.mpr ⟨t,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩))⟩⟩
  · exact mem_biUnion.mpr ⟨t,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hy⟩))⟩⟩

variable (P Q : Fin M → IndexPair n) (a : Input n → ℝ)
theorem value_opp (v : Vertex n) : value a (opp v) = -value a v := by
  rcases v with ⟨b,p⟩
  cases b <;> simp [value,opp]

noncomputable def weight : XYSort.Signed.Coord n M → ℝ := Sum.elim a (gap P Q a)

theorem basis_eval (w : XYSort.Signed.Coord n M → ℝ) (x : XYSort.Signed.Coord n M) : Forest.eval w (basis x) = w x := by
  simp [Forest.eval,basis]

theorem basis_mass (x : XYSort.Signed.Coord n M) : Forest.mass (basis x) = 1 := by
  unfold Forest.mass
  rw [sum_eq_single x]
  · simp [basis]
  · intro i _ h; simp [basis,h]
  · simp

theorem label_eval_P (i : Fin M) :
    Forest.eval (weight P Q a) (label true P i) =
    value a ((encode n).symm (L true Q i)) - value a ((encode n).symm (R true Q i)) := by
  simp [label, Forest.eval_sub, Forest.eval_add, basis_eval, weight, gap, value, L, R]
  ring

theorem label_eval_Q (i : Fin M) :
    Forest.eval (weight P Q a) (label false Q i) =
    value a ((encode n).symm (L false P i)) - value a ((encode n).symm (R false P i)) := by
  simp [label, Forest.eval_add, basis_eval, weight, gap, value, L, R]

theorem label_mass (neg : Bool) (A : Fin M → IndexPair n) (i : Fin M) :
    Forest.mass (label neg A i) ≤ 3 := by
  have add3 (p q r : XYSort.Signed.Coord n M) :
      Forest.mass (basis p + (basis q + basis r)) ≤ 3 :=
    (Forest.mass_add _ _).trans ((Nat.add_le_add_left (Forest.mass_add _ _) _).trans
      (by simp [basis_mass]))
  cases neg
  · exact add3 _ _ _
  · let u : XYSort.Signed.Coord n M → ℤ :=
      basis (.inl (false,(A i).1)) + basis (.inl (true,(A i).2))
    have hu : Forest.mass (-u) = Forest.mass u := by simp [Forest.mass]
    change Forest.mass (basis (.inr i) - u) ≤ 3
    rw [sub_eq_add_neg]
    apply (Forest.mass_add _ _).trans
    rw [hu,basis_mass]
    exact (Nat.add_le_add_left (Forest.mass_add _ _) _).trans (by simp [basis_mass])

theorem label_input (neg : Bool) (A : Fin M → IndexPair n) (X : LightTape n d T ℓ) (i : Fin M)
    (hf : ∃ t, fires A X t i) (x : Input n) (hx : x ∉ selected X) :
    label neg A i (.inl x) = 0 := by
  obtain ⟨hp,hq⟩ := selected_of_fires A X i hf
  have hp' : x ≠ (false,(A i).1) := fun h => hx (h ▸ hp)
  have hq' : x ≠ (true,(A i).2) := fun h => hx (h ▸ hq)
  cases neg <;> simp [label,basis,hp',hq']

theorem label_gap (neg : Bool) (A : Fin M → IndexPair n) (i j : Fin M) (h : j ≠ i) :
    label neg A i (.inr j) = 0 := by
  cases neg <;> simp [label,basis,h]

end XYSort.Signed
end

-- Solutions.LightExpressions
section
namespace XYSort.Signed
open Finset
variable {n M d T ℓ : ℕ} [NeZero d]
variable (P Q : Fin M → IndexPair n) (X : LightTape n d T ℓ)
theorem vertex_card (n : ℕ) : Fintype.card (Vertex n) = 4*n :=
  (Fintype.card_congr (encode n)).trans (Fintype.card_fin _)

end XYSort.Signed
end

-- Solutions.Compress
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ} {α : Type} [Fintype α]
theorem sum_compress {R : Type} [AddCommMonoid R] (U : Finset α)
    (f : α → R) (hz : ∀ i, i ∉ U → f i = 0) :
    ∑ i, f (coordOf U i) = ∑ i, f i := by
  rw [show (∑ i, f (coordOf U i)) = ∑ i : U, f i from
    U.equivFin.symm.sum_comp (fun i => f i),Finset.sum_coe_sort]
  exact (sum_subset (subset_univ U) (fun x _ => hz x))

end XYSort.Signed
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

end XYSort
end

-- Solutions.TapePrefix
section
namespace XYSort
open Finset
/-- Each accepted prefix can be followed by any suffix. -/
theorem tapePrefix_card {B m k : ℕ} (h : m ≤ m+k) (A : Finset (Fin m → Fin B)) :
    (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card =
      A.card * Fintype.card (Fin k → Fin B) := by
  rw [← card_univ,← card_product]
  apply card_equiv (Fin.appendEquiv m k).symm
  intro w
  simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
  rfl

/-- A uniform random tape of length t restricts to a uniform tape of
every smaller length. The event need only depend on the prefix. -/
theorem prefix_fraction {B m t : ℕ} (hb : 0 < B) (h : m ≤ t)
    (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w => tapePrefix (B := B) h w ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have : Nonempty (Fin k → Fin B) := ⟨fun _ => ⟨0,hb⟩⟩
  have pos : 0 < (Fintype.card (Fin k → Fin B) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [tapePrefix_card h A, Fintype.card_congr (Fin.appendEquiv (α := Fin B) m k).symm,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ pos.ne']

/-- Reading any distinct slots of a uniform tape gives the same distribution
as a fresh tape of the corresponding length, even for nonconsecutive slots. -/
theorem slots_fraction {B m t : ℕ} (hb : 0 < B) (slots : Fin m → Fin t)
    (hi : Function.Injective slots) (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  have h : m ≤ t := by simpa using Fintype.card_le_of_injective slots hi
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE h) slots
    (Fin.castLEEmb h).injective hi
  have same : (univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card =
      (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card := by
    let e : Equiv.Perm (Fin t → Fin B) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    apply card_equiv e
    intro w
    have spec : tapePrefix h (e w) = w ∘ slots := by
      funext i
      change w (σ (Fin.castLE h i)) = w (slots i)
      rw [hσ]
    simp only [mem_filter,mem_univ,spec]
  rw [same]
  exact prefix_fraction hb h A

end XYSort
end

-- Solutions.JointSlots
section
namespace XYSort
open Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B t s : ℕ}
/-- The index set of the requested slots need not itself be an interval. -/
theorem indexed_slots (hb : 0 < B) (f : I → Fin t) (hf : Function.Injective f)
    (A : Finset (I → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => w ∘ f ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (I → Fin B) := by
  let e := Fintype.equivFin I
  let move := e.arrowCongr (Equiv.refl (Fin B))
  have h := slots_fraction hb (f ∘ e.symm) (hf.comp e.symm.injective) (A.map move.toEmbedding)
  have back (w : Fin t → Fin B) : move.symm (w ∘ (f ∘ e.symm)) = w ∘ f := by
    funext i
    change w (f (e.symm (e i))) = _
    rw [e.symm_apply_apply]
    rfl
  simp only [mem_map_equiv,back,card_map,← Fintype.card_congr move] at h
  exact h

/-- Two injectively indexed, disjoint families of positions on the same
uniform tape have the full product law. -/
theorem joint_indexed_slots (hb : 0 < B) (f : I → Fin t) (g : J → Fin t)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (disjoint : ∀ i j, f i ≠ g j) (A : Finset ((I → Fin B) × (J → Fin B))) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ f,w ∘ g) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) =
      (A.card : ℝ) / Fintype.card ((I → Fin B) × (J → Fin B)) := by
  have inj : Function.Injective (Sum.elim f g) := by
    rintro (i|j) (i'|j') h
    · exact congrArg Sum.inl (hf h)
    · exact (disjoint i j' h).elim
    · exact (disjoint i' j h.symm).elim
    · exact congrArg Sum.inr (hg h)
  let e := Equiv.sumArrowEquivProdArrow I J (Fin B)
  have h := indexed_slots hb (Sum.elim f g) inj (A.map e.symm.toEmbedding)
  simp only [mem_map_equiv,Equiv.symm_symm,card_map,Fintype.card_congr e] at h
  exact h

theorem joint_slots (hb : 0 < B) (f : I → Fin t) (g : Fin s → Fin t)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (disjoint : ∀ i j, f i ≠ g j) (A : Finset ((I → Fin B) × (Fin s → Fin B))) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ f,w ∘ g) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) =
      (A.card : ℝ) / Fintype.card ((I → Fin B) × (Fin s → Fin B)) :=
  joint_indexed_slots hb f g hf hg disjoint A

end XYSort
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

end XYSort
end

-- Solutions.KeyCells
section
namespace XYSort.RAM
open Finset
variable {n : ℕ}
theorem indexCell_val (i : Cell n) : (indexCell n i).val = i.1.val*n + i.2.val := by
  change i.2.val + n*i.1.val = _
  rw [Nat.mul_comm, Nat.add_comm]

end XYSort.RAM
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.CompareCells
section
namespace XYSort.RAM
variable {n : ℕ}
theorem indexCell_decode (p : Cell n) :
    (indexCell n p).val / n = p.1.val ∧ (indexCell n p).val % n = p.2.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  rw [indexCell_val,Nat.add_comm,Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt p.2.isLt,Nat.zero_add,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt p.2.isLt]
  exact ⟨rfl,rfl⟩

end XYSort.RAM
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.OutputLoop
section
namespace XYSort.RAM
variable {n base i : ℕ}
theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count
end

-- Solutions.MinorBitSum
section
namespace XYSort.Claim55
open Finset Matrix NormalSolve
theorem det_nat_bound {J : Type} [Fintype J] [DecidableEq J] {n w b : ℕ}
    (_hn : 2 ≤ n) (size : Fintype.card J ≤ n^w) (A : Matrix J J ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ n^b) : A.det.natAbs ≤ n^((w+b)*Fintype.card J) := by
  let N := Fintype.card J
  let absHom : ℤ →* ℕ :=
    { toFun := Int.natAbs, map_one' := Int.natAbs_one, map_mul' := Int.natAbs_mul }
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm J, ∏ _ : J, n^b := by
      apply sum_le_sum
      intro σ _
      rw [Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul]
      exact (map_prod absHom (fun i => A (σ i) i) univ).le.trans
        (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => ha (σ i) i))
    _ = N.factorial * (n^b)^N := by simp [Fintype.card_perm,N]
    _ ≤ (n^w)^N * (n^b)^N :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left size N))
    _ = _ := by rw [← mul_pow,← pow_add,← pow_mul]

end XYSort.Claim55
end

-- Solutions.IntegerPivot
section
namespace XYSort.Blocks
open Matrix Finset
/-- The pivot matrix uses the same selected columns at every time.
Multiplying the restricted row by its inverse gives the coefficients α. -/
theorem pivot_inverse {m q : ℕ} {P : Finset (Fin m)} {good : Finset (Fin m)}
    {g : Fin m → Fin q → ℤ} {α : Fin m → Fin m → ℚ}
    (h : PivotBasis (ratRows g) good P α) :
    ∃ c : P → Fin q,
      let U := Matrix.of (fun i j : P => (g i (c j):ℝ))
      IsUnit U ∧ ∀ t ∈ good, ∀ j : P,
        (∑ k : P, (g t (c k):ℝ) * U⁻¹ k j) = (α t j:ℝ) := by
  obtain ⟨C,hC,T,applyT,applyGood⟩ := h.square_columns
  let e : P ≃ C := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hC.symm)
  let c : P → Fin q := fun k => e k
  let U := Matrix.of (fun i j : P => (g i (c j):ℝ))
  let b (j : P) : P → ℚ := Pi.single j 1
  let V : Matrix P P ℝ := Matrix.of fun k j => (T (b j) (e k):ℝ)
  have move (t : Fin m) (j : P) :
      (∑ k : P, (g t (c k):ℝ) * V k j) =
        ((∑ i : C, ratRows g t i * T (b j) i : ℚ):ℝ) := by
    rw [Rat.cast_sum]
    simpa only [Rat.cast_mul,ratRows,Rat.cast_intCast,c,V,of_apply] using
      e.sum_comp (fun i : C => (g t i:ℝ) * (T (b j) i:ℝ))
  have right : U * V = 1 := by
    ext i j
    rw [mul_apply,one_apply]
    change (∑ k : P, (g i (c k):ℝ) * V k j) = _
    rw [move,applyT]
    by_cases hij : i = j <;> simp [b,hij]
  refine ⟨c,(isUnit_iff_isUnit_det U).mpr (isUnit_det_of_right_inverse right),?_⟩
  intro t ht j
  change (∑ k : P, (g t (c k):ℝ) * U⁻¹ k j) = _
  rw [inv_eq_right_inv right,move,applyGood _ _ ht]
  simp [b,Pi.single_apply]

end XYSort.Blocks
end

-- Solutions.MixedCompress
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ}
variable (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M))
theorem sum_coords {R : Type} [AddCommMonoid R] (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (f : MixedCoord n M K → ℤ → R) (hzero : ∀ x, f x 0 = 0) :
    (∑ j : Fin U.card, f (.inl (coordOf U j)) (compactInputs P Q Φ U i j)) +
    (∑ j : G, f (.inr j) (compactGaps P Q Φ G i j)) =
      ∑ x, f x (row P Q Φ i x) := by
  let a := fun j => f (.inl j) (row P Q Φ i (.inl j))
  let b := fun j => f (.inr j) (row P Q Φ i (.inr j))
  have h₁ (j) (hj : j ∉ U) : a j = 0 := by
    have h (x) := ins x j hj
    simp [a,row,h,hzero]
  have h₂ (j) (_ : j ∈ univ) (hj : j ∉ G) : b j = 0 := by
    have h (x) := gaps x j hj
    simp [b,row,h,hzero]
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_compress U a h₁)
    ((sum_coe_sort G b).trans (sum_subset (subset_univ G) h₂))

theorem compact_mass (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0) :
    Forest.mass (compactInputs P Q Φ U i) + Forest.mass (compactGaps P Q Φ G i) =
      Forest.mass (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun _ z => z.natAbs) (fun _ => rfl)

theorem compact_identity (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (a : Input n → ℝ) (w : Fin K → ℝ) :
    Forest.eval (Sum.elim a w ∘ coordOf U) (compactInputs P Q Φ U i) +
      Forest.eval (gap P Q a ∘ (Subtype.val : G → Fin M)) (compactGaps P Q Φ G i) =
      Forest.eval (mixedWeight P Q a w) (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun x z => (z : ℝ) * mixedWeight P Q a w x) (by simp)

end XYSort.Cross
end

-- Solutions.MixedLight
section
namespace XYSort.Cross
open Finset Filter Signed
variable {n M m q : ℕ}
/-- Request connectivity computed on the subsequence transfers to the original
timeline. Monotonicity guarantees that every earlier request is already
connected by the cutoff of the current comparison. -/
theorem paired_subsequence (P Q : Fin M → IndexPair n) (X : RoundTape n)
    (e : Fin m → Fin M) (mono : Monotone e)
    (l r : ℕ → Vertex n) (h : ∀ j, Requested P Q X l r (e j))
    (i : Fin m) (hi : i ∉ lightExceptions (P ∘ e) (Q ∘ e) X) :
    LightPaired P Q l r (e i) := by
  simp only [lightExceptions,mem_union,unjoined,mem_filter,mem_univ,true_and,
    not_or,ne_eq,not_not] at hi
  let cut := fun j => 4*(e j).val+4
  have sm : Monotone cut := fun _ _ hle =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 (mono hle)) 4
  have neg := reqC_paired (L true (Q ∘ e)) (R true (Q ∘ e)) (fires (P ∘ e) X)
    l r cut (encode n).symm opp opp_inv sm
  have pos := reqC_paired (L false (P ∘ e)) (R false (P ∘ e)) (fires (Q ∘ e) X)
    l r cut (encode n).symm opp opp_inv sm
  simp only [L,R,Equiv.symm_apply_apply,opp,Bool.not_true,Bool.not_false,
    Function.comp_apply] at neg pos
  constructor
  · simpa [cut,L,R,opp] using pos (fun t j fire => (h j).2 ⟨t,fire⟩) hi.2
  · simpa [cut,L,R,opp] using neg (fun t j fire => (h j).1 ⟨t,fire⟩) hi.1

/-- Claim 4.2 on a mixed sequence. The exceptional rows are fixed before
the ambient forest is chosen, so the other edges may depend on the tape. -/
theorem mixed_light :
    ∀ᶠ n : ℕ in atTop, ∀ M q : ℕ, q ≤ n →
    ∀ (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i = tag j → P i = P j → i = j) →
      (∀ i j, tag i = tag j → Q i = Q j → i = j) →
      ∃ B : Finset (RoundTape n),
        (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
        ∀ X ∉ B, selection_size X < volumeLimit n ∧
        ∃ E : Finset (Fin M), E.card ≤ 2 * groupLoss n q ∧
          ∀ l r : ℕ → Vertex n,
          (∀ i, LightAt tag P Q (lightR n) i → Requested P Q X l r i) →
          ∀ i ∉ E, LightAt tag P Q (lightR n) i → LightPaired P Q l r i := by
  classical
  filter_upwards [claim42] with n h42
  intro M q hq tag P Q hp hq'
  let S := univ.filter (LightAt tag P Q (lightR n))
  let e := S.orderEmbOfFin rfl
  have light (i : Fin S.card) : LightAt tag P Q (lightR n) (e i) :=
    (mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
  have hl := light_subsequence tag P Q e e.monotone e.injective light
  obtain ⟨B,prob,ok⟩ := h42 S.card q hq (tag ∘ e) (P ∘ e) (Q ∘ e) hl
    (fun _ _ h1 h2 => e.injective (hp _ _ h1 h2))
    (fun _ _ h1 h2 => e.injective (hq' _ _ h1 h2))
  refine ⟨B,prob,?_⟩
  intro X hx
  obtain ⟨size,loss⟩ := ok X hx
  refine ⟨size,(lightExceptions (P ∘ e) (Q ∘ e) X).image e,card_image_le.trans loss,?_⟩
  intro l r req i hi hl'
  have hmem : i ∈ Set.range e := by
    unfold e
    rw [range_orderEmbOfFin]
    exact mem_filter.mpr ⟨mem_univ _,hl'⟩
  obtain ⟨j,rfl⟩ := hmem
  exact paired_subsequence P Q X e e.monotone l r (fun k => req _ (light k)) j
    (fun hj => hi (mem_image_of_mem e hj))

end XYSort.Cross
end

-- Solutions.MixedRow
section
namespace XYSort.Cross
open Finset Signed
variable {n M K q : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin q} {D : HeavyData n M K} {X : RoundTape n}
  {l r : ℕ → Vertex n} {lab : ℕ → MixedCoord n M K → ℤ}
theorem pair_format (S : Forest.State (Vertex n) (MixedCoord n M K))
    (t : Fin M) (both : LightPaired P Q l r t ∨ HeavyPaired P Q D l r t) :
    let φ := Forest.phi S opp
    ∃ x y u v : Vertex n,
      Forest.paired l r opp (4*t.val+4) x y ∧ Forest.paired l r opp (4*t.val+4) u v ∧
      row P Q (formula S) t = φ x + φ y + (φ u + φ v) ∧
      ∀ a, value a x + value a y + (value a u + value a v) = gap P Q a t := by
  intro φ
  rcases both with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · refine ⟨_,_,_,_,hl,hr,?_,?_⟩
    · funext i
      simp [row,formula,φ,Forest.phi,opp]
      ring
    · intro a
      simp [value,gap]
      ring
  · refine ⟨_,_,_,_,hl,hr,?_,?_⟩
    · funext i
      cases D.b t <;> cases D.c t <;>
        simp [row,formula,φ,Forest.phi,opp,term,pairCoord] <;> ring
    · intro a
      cases D.b t <;> cases D.c t <;>
        simp [value,gap,term,pairCoord] <;> ring

theorem ScheduleOK.row_spec (s : ScheduleOK tag P Q D X l r lab)
    (hn : 16 ≤ n) (t : Fin M) (both : LightPaired P Q l r t ∨ HeavyPaired P Q D l r t) :
    let C := row P Q (formula (Forest.scan l r lab (4*M))) t
    Forest.mass C ≤ n^4 ∧ (∀ j, t < j → C (.inr j) = 0) ∧
      ∀ a, Forest.eval (mixedWeight P Q a (D.w a)) C = 2 * gap P Q a t := by
  intro C
  obtain ⟨x,y,u,v,hl,hr,eq,val⟩ := pair_format (Forest.scan l r lab (4*M)) t both
  have cut : 4*t.val+4 ≤ 4*M := by omega
  have exactrow (a) := Forest.good_comparison l r lab opp cut hl hr (mixedWeight P Q a (D.w a))
    (value a) (value_opp a) (fun j hj _ => (s.2.2 j hj).2.2.2.2 a)
  unfold C
  rw [eq]
  refine ⟨?_,?_,fun a => (exactrow a).2.trans (congrArg (2*·) (val a))⟩
  · have h := Forest.good_mass (B := 2+8*n) l r lab opp cut
      (fun j hj => (s.2.2 j ((Forest.mem_kept _ _ _).mp hj).1).1) hl hr
    rw [vertex_card] at h
    apply h.trans
    have low := Nat.pow_le_pow_left hn 2
    calc
      _ ≤ 160*n^2 := by nlinarith
      _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · intro j hj
    apply (exactrow 0).1
    intro k hk _
    exact (s.2.2 k (by omega)).2.2.1 j (by omega)

end XYSort.Cross
end

-- Solutions.ForestHeight
section
namespace XYSort.Forest
variable {V I : Type} [DecidableEq V] (l r : ℕ → V) (e : ℕ → I → ℤ)
/-- The representative of each component has zero potential. -/
theorem scan_root (t : ℕ) (x : V) :
    let S := scan l r e t
    S.name (S.name x) = S.name x ∧ S.pot (S.name x) = 0 := by
  induction t generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    dsimp only [scan] at ih ⊢
    by_cases h : (scan l r e t).name (l t) = (scan l r e t).name (r t)
    · simpa only [join,if_pos h] using ih x
    by_cases hx : (scan l r e t).name x = (scan l r e t).name (l t)
    · simp [join,h,hx,(ih (r t)).1,(ih (r t)).2,Ne.symm h]
      rfl
    · simp [join,h,hx,(ih x).1,(ih x).2]
      rfl

variable [Fintype I] [Fintype V]
theorem pot_mass {t B : ℕ} (hc : ∀ k ∈ kept l r e t, mass (e k) ≤ B) (x : V) :
    mass ((scan l r e t).pot x) ≤ Fintype.card V * B := by
  obtain ⟨he,hz⟩ := scan_root l r e t x
  have h := diff_mass l r e hc ((connected_iff l r e t).mpr he.symm)
  rwa [hz,sub_zero] at h

theorem phi_mass {t B : ℕ} (opp : V → V) (hc : ∀ k ∈ kept l r e t, mass (e k) ≤ B)
    (x : V) : mass (phi (scan l r e t) opp x) ≤ 2 * Fintype.card V * B := by
  unfold phi
  rw [sub_eq_add_neg,Nat.mul_assoc,two_mul]
  apply (mass_add _ _).trans
  apply Nat.add_le_add (pot_mass l r e hc x)
  simpa [mass] using pot_mass l r e hc (opp x)

end XYSort.Forest
namespace XYSort.Cross
open Signed
variable {n M K q : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin q} {D : HeavyData n M K} {X : RoundTape n}
  {l r : ℕ → Vertex n} {lab : ℕ → MixedCoord n M K → ℤ}
theorem ScheduleOK.formula_mass (s : ScheduleOK tag P Q D X l r lab)
    (hn : 16 ≤ n) (i : Input n) :
    Forest.mass (formula (Forest.scan l r lab (4*M)) i) ≤ n^4 := by
  have h := Forest.phi_mass (t := 4*M) (B := 2+8*n) l r lab opp
    (fun j hj => (s.2.2 j ((Forest.mem_kept _ _ _).mp hj).1).1) (false,i)
  rw [vertex_card] at h
  apply h.trans
  have low := Nat.pow_le_pow_left hn 2
  calc
    _ ≤ 80*n^2 := by nlinarith
    _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end XYSort.Cross
end

-- Solutions.MixedSchedule
section
namespace XYSort.Cross
open Finset Signed
open scoped Classical
variable {n M K q : ℕ} {I : Type}
section Schedule
variable (hn : 0 < n) (p : Fin M → Bool → Proposal n I)
theorem step_edge (t : Fin M) (b : Bool) :
    let k := 4*t.val + (if b then 2 else 0)
    left hn p k = (p t b).u ∧ right hn p k = opp (p t b).v ∧
    left hn p (k+1) = (p t b).v ∧ right hn p (k+1) = opp (p t b).u := by
  intro k
  have h₀ : step hn p k = p t b := by
    have h : k/4 = t.val := by unfold k; split <;> omega
    have m : decide (2 ≤ k%4) = b := by cases b <;> simp [k]
    simp [step,h,m,t.isLt]
  have h₁ : step hn p (k+1) = p t b := by
    have h : (k+1)/4 = t.val := by unfold k; split <;> omega
    have m : decide (2 ≤ (k+1)%4) = b := by cases b <;> simp [k]; omega
    simp [step,h,m,t.isLt]
  have h : k%2 = 0 := by unfold k; split <;> omega
  simp [left,right,h₀,h₁,h,show (k+1)%2 ≠ 0 by omega]

private theorem step_paired (t : Fin M) (b : Bool) :
    Forest.paired (left hn p) (right hn p) opp (4*t.val+4) (p t b).u (p t b).v := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := step_edge hn p t b
  constructor
  · intro f hf
    rw [← h₀,← h₁]
    exact hf _ (by split <;> omega)
  · intro f hf
    rw [← h₂,← h₃]
    exact hf _ (by split <;> omega)

private theorem step_eval [Fintype I] (w : I → ℝ) (a : Input n → ℝ)
    (he : ∀ i b, Forest.eval w (p i b).z = value a (p i b).u + value a (p i b).v) (k : ℕ) :
    Forest.eval w (step hn p k).z = value a (left hn p k) - value a (right hn p k) := by
  have h : Forest.eval w (step hn p k).z =
      value a (step hn p k).u + value a (step hn p k).v := by
    unfold step
    split
    · exact he _ _
    · simp [loop,Forest.eval,value_opp]
  rw [h]
  unfold left right
  dsimp only
  split <;> rw [value_opp] <;> ring

end Schedule
variable {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n} {D : HeavyData n M K}
def Valid (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (X : RoundTape n)
    (i : Fin M) (s : Proposal n (MixedCoord n M K)) : Prop :=
  Forest.mass s.z ≤ 2+8*n ∧
  (∀ x, x ∉ sources D X → s.z (.inl x) = 0) ∧
  (∀ j, i < j → s.z (.inr j) = 0) ∧
  (∃ S : Finset (Fin M), S.card ≤ 2 ∧ ∀ j, j ∉ D.G → j ∉ S → s.z (.inr j) = 0) ∧
  ∀ a, Forest.eval (mixedWeight P Q a (D.w a)) s.z = value a s.u + value a s.v

private theorem loop_valid (P Q : Fin M → IndexPair n) (D : HeavyData n M K)
    (X : RoundTape n) (i : Fin M) (u : Vertex n) : Valid P Q D X i (loop u) := by
  refine ⟨by simp [loop,Forest.mass], fun _ _ => rfl, fun _ _ => rfl,
    ⟨∅, by simp, fun _ _ _ => rfl⟩,?_⟩
  intro a
  simp [loop,Forest.eval,value_opp]

private theorem embed_mass (z : XYSort.Signed.Coord n M → ℤ) :
    Forest.mass (embedLabel (K := K) z) = Forest.mass z := by
  simp [Forest.mass,Fintype.sum_sum_type,embedLabel]

private theorem embed_eval (a : Input n → ℝ) (w : Fin K → ℝ) (z : XYSort.Signed.Coord n M → ℤ) :
    Forest.eval (mixedWeight P Q a w) (embedLabel z) = Forest.eval (weight P Q a) z := by
  simp [Forest.eval,Fintype.sum_sum_type,embedLabel,mixedWeight,weight]

private theorem request_valid (hn : 0 < n) (neg : Bool) (A B : Fin M → IndexPair n)
    (X : RoundTape n) (i : Fin M)
    (h : ∀ a, Forest.eval (weight P Q a) (label neg A i) =
      value a (neg,false,(B i).1) + value a (neg,true,(B i).2)) :
    Valid P Q D X i (request neg A B X i) := by
  unfold request
  split
  next fire =>
    refine ⟨?_,?_,?_,⟨{i}, by simp, ?_⟩,?_⟩
    · exact (embed_mass _).le.trans ((label_mass neg A i).trans (by omega))
    · rintro (x|x) hx
      · apply label_input neg A X i fire x
        exact fun hx' => hx (mem_union_left _ (mem_image_of_mem _ hx'))
      · rfl
    · exact fun j hj => label_gap neg A i j hj.ne'
    · exact fun j _ hj => label_gap neg A i j (by simpa using hj)
    · intro a
      exact (embed_eval a (D.w a) _).trans (h a)
  next => exact loop_valid _ _ _ _ _ _

private theorem complementary (a : Input n → ℝ) (i : Fin M) (b c : Bool) :
    gap P Q a i - (value a (term false b (P i)) + value a (term true c (Q i))) =
      value a (term false (!b) (P i)) + value a (term true (!c) (Q i)) := by
  cases b <;> cases c <;> simp [gap,value,term,pairCoord] <;> ring

private theorem heavy_valid (h : HeavyOK tag P Q (lightR n) D) (X : RoundTape n)
    (i : Fin M) (hi : ¬ LightAt tag P Q (lightR n) i) (b : Bool) :
    Valid P Q D X i (heavy P Q D i b) := by
  obtain ⟨hm,hu,hf,hg,⟨j,hj⟩,he⟩ := h.valid i hi
  have hs : ∀ x, x ∉ sources D X → D.e i (.inl x) = 0 := by
    rintro (x|x) hx
    · exact hu x
    · exact hf x fun h => hx (mem_union_right _ (mem_image_of_mem _ h))
  cases b
  · exact ⟨by simpa [heavy] using hm.trans (show 1+8*n ≤ 2+8*n by omega), hs, hg,
      ⟨{j},by simp,fun k hk hkj => hj k hk (by simpa using hkj)⟩,he⟩
  · simp only [heavy,if_true,Valid]
    refine ⟨?_,?_,?_,⟨{i,j},?_,?_⟩,?_⟩
    · rw [sub_eq_add_neg]
      apply (Forest.mass_add _ _).trans
      rw [embed_mass,basis_mass,show Forest.mass (-D.e i) = Forest.mass (D.e i) by simp [Forest.mass]]
      omega
    · rintro (x|x) hx <;> rw [Pi.sub_apply,hs _ hx] <;> simp [embedLabel,basis]
    · intro k hk
      simp [hg k hk,embedLabel,basis,hk.ne']
    · exact (card_insert_le _ _).trans (by simp)
    · intro k hk hkj
      simp only [mem_insert,mem_singleton,not_or] at hkj
      simp [hj k hk hkj.2,embedLabel,basis,hkj.1]
    · intro a
      rw [Forest.eval_sub,embed_eval,basis_eval,he]
      exact complementary a i _ _

private theorem proposals_valid (hn : 0 < n) (h : HeavyOK tag P Q (lightR n) D)
    (X : RoundTape n) (i : Fin M) (b : Bool) :
    Valid P Q D X i (proposals tag P Q D X i b) := by
  unfold proposals
  split
  · split
    · apply request_valid hn
      intro a
      simpa [L,R,value] using label_eval_Q P Q a i
    · apply request_valid hn
      intro a
      simpa [L,R,value,sub_eq_add_neg] using label_eval_P P Q a i
  next hi => exact heavy_valid h X i hi b

theorem exact_schedule (hn : 0 < n) (h : HeavyOK tag P Q (lightR n) D) (X : RoundTape n) :
    let p := proposals tag P Q D X
    ScheduleOK tag P Q D X (left hn p) (right hn p) (fun k => (step hn p k).z) := by
  intro p
  refine ⟨?_,?_,?_⟩
  · intro i hi
    constructor
    · intro hf
      have eq : p i false = (⟨(true,false,(Q i).1),(true,true,(Q i).2),
          embedLabel (label true P i)⟩ : Proposal n (MixedCoord n M K)) := by
        simp [p,proposals,hi,request,hf]
      have hp := step_paired hn p i false
      rwa [eq] at hp
    · intro hf
      have eq : p i true = (⟨(false,false,(P i).1),(false,true,(P i).2),
          embedLabel (label false Q i)⟩ : Proposal n (MixedCoord n M K)) := by
        simp [p,proposals,hi,request,hf]
      have hp := step_paired hn p i true
      rwa [eq] at hp
  · intro i hi
    have he (b : Bool) : p i b = heavy P Q D i b := by simp [p,proposals,hi]
    have h₀ := step_paired hn p i false
    have h₁ := step_paired hn p i true
    rw [he] at h₀ h₁
    exact ⟨h₀,h₁⟩
  · intro k hk
    have lt : k / 4 < M := by omega
    have v : Valid P Q D X ⟨k/4,lt⟩ (step hn p k) := by
      rw [step,dif_pos lt]
      exact proposals_valid hn h X _ _
    exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,fun a =>
      step_eval hn p _ a (fun i b => (proposals_valid hn h X i b).2.2.2.2 a) k⟩

end XYSort.Cross
end

-- Solutions.Auxiliary
section
namespace XYSort.Auxiliary
open Finset
variable {V I : Type} {r T : ℕ}
variable (E : ℕ → Fin r → V × V)
theorem extends_old (t : ℕ) : relation E t ≤ relation E (t+1) := by
  intro x y h
  rw [relation]
  exact Relation.EqvGen.rel x y (.inl h)

theorem joins_new (t : ℕ) (fresh : FreshBatch (relation E t) (E t)) (i : Fin r) :
    (relation E (t+1)).r (E t i).1 (E t i).2 := by
  rw [relation]
  exact Relation.EqvGen.rel _ _ (.inr ⟨fresh,i,rfl⟩)

theorem count [Fintype V] [DecidableEq V]
    (deg : ∀ t < T, ∀ v, (univ.filter (fun i => (E t i).1 = v)).card +
      (univ.filter (fun i => (E t i).2 = v)).card ≤ 2) :
    freshCount (relation E) E T * r ≤ 2 * Fintype.card V * Nat.log 2 (Fintype.card V) :=
  repeated_bound _ _ (fun t _ => extends_old E t) (fun t _ => joins_new E t) deg

variable [NeZero r]
private theorem edge_at {t : ℕ} (fresh : FreshBatch (relation E t) (E t))
    (i : Fin r) : edge E (i.val+r*t) = E t i := by
  have hd : (i.val+r*t) / r = t := by
    rw [Nat.add_mul_div_left _ _ (NeZero.pos r), Nat.div_eq_of_lt i.isLt, zero_add]
  have hi : index r (i.val+r*t) = i := Fin.ext (by simp [index, Nat.mod_eq_of_lt i.isLt])
  simp [edge,hd,hi,fresh]

theorem recorded (t : ℕ) (x y : V) (conn : (relation E t).r x y) :
    Forest.Connected (lhs E) (rhs E) (r*t) x y := by
  intro f H
  induction t generalizing x y with
  | zero =>
    rw [relation] at conn
    exact congrArg f conn
  | succ t ih =>
    have prev : ∀ k < r*t, f (lhs E k) = f (rhs E k) := by
      intro k hk
      apply H
      rw [Nat.mul_succ]
      omega
    rw [relation] at conn
    induction conn with
    | rel a b h =>
      rcases h with h | ⟨fresh,i,eq⟩
      · exact ih a b h prev
      · have hi := H (i.val+r*t) (by rw [Nat.mul_succ]; omega)
        simpa [lhs,rhs,edge_at E fresh i,eq] using hi
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h g => exact h.trans g

variable [DecidableEq V]
variable (gap : ℕ → Fin r → I → ℤ) (var : ℕ → I → ℤ)
private theorem usesFresh (k : ℕ)
    (hk : Forest.taken (lhs E) (rhs E) (label gap var) k) :
    FreshBatch (relation E (k/r)) (E (k/r)) := by
  by_contra h
  apply hk
  simp [lhs,rhs,edge,h]

omit [DecidableEq V] [NeZero r] in
theorem first_spec {t : ℕ} (h : ¬ FreshBatch (relation E t) (E t)) :
    (relation E t).r (E t (first E h)).1 (E t (first E h)).2 :=
  (mem_linked E _ _).mp ((linked E t).min'_mem _)

theorem expression_support (t : ℕ) (j : I)
    (hgap : ∀ u ≤ t, ∀ i, gap u i j = 0)
    (hvar : ∀ u ≤ t, FreshBatch (relation E u) (E u) → var u j = 0) :
    expression E gap var t j = 0 := by
  unfold expression
  split
  next h => exact hvar t le_rfl h
  next h =>
    have empty := Forest.untouched (lhs E) (rhs E) (label gap var) j (r*t)
    have zero (k : ℕ) (hk : k < r*t) (taken : Forest.taken (lhs E) (rhs E) (label gap var) k) :
        label gap var k j = 0 := by
      have hu : k/r < t := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (by rwa [mul_comm])
      simp [label,hgap _ hu.le,hvar _ hu.le (usesFresh E gap var _ taken)]
    simp [empty zero, hgap t le_rfl]

variable [Fintype I]
/-- For every occurrence the shared cross sum plus the complementary
difference equals its gap. This suffices for correctness even if many
candidate edges in an inserted batch are ignored by the forest scan. -/
theorem expression_value (t : ℕ) (w : I → ℝ) (a : V → ℝ) (cross : ℕ → ℝ)
    (hgap : ∀ u ≤ t, ∀ i, Forest.eval w (gap u i) =
      cross u + (a (E u i).1 - a (E u i).2))
    (hvar : ∀ u ≤ t, FreshBatch (relation E u) (E u) → Forest.eval w (var u) = cross u) :
    Forest.eval w (expression E gap var t) = cross t := by
  unfold expression
  split
  next h => exact hvar t le_rfl h
  next h =>
    have labels (k : ℕ) (hk : k < r*t) (take : Forest.taken (lhs E) (rhs E) (label gap var) k) :
        Forest.eval w (label gap var k) = a (lhs E k) - a (rhs E k) := by
      have hu : k/r < t := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (by rwa [mul_comm])
      have hf := usesFresh E gap var k take
      rw [label, Forest.eval_sub, hgap _ hu.le, hvar _ hu.le hf]
      simp [lhs,rhs,edge,hf]
    let i := first E h
    have conn := recorded E t (E t i).1 (E t i).2 (first_spec E h)
    have path := Forest.exact_diff (lhs E) (rhs E) (label gap var) w a (r*t) labels
      ((Forest.connected_iff _ _ _ _).mp conn)
    dsimp only
    rw [Forest.eval_sub, hgap t le_rfl, path]
    ring

private theorem mass_sub (p q : I → ℤ) :
    Forest.mass (p - q) ≤ Forest.mass p + Forest.mass q := by
  rw [sub_eq_add_neg]
  have h := Forest.mass_add p (-q)
  simpa [Forest.mass] using h

/-- Each primary edge uses just one auxiliary path. If each new variable and
source gap has unit mass, that path contributes at most twice the number of
vertices to the total absolute coefficient bound. -/
theorem expression_mass [Fintype V] (t : ℕ)
    (hgap : ∀ u ≤ t, ∀ i, Forest.mass (gap u i) ≤ 1)
    (hvar : ∀ u ≤ t, FreshBatch (relation E u) (E u) → Forest.mass (var u) ≤ 1) :
    Forest.mass (expression E gap var t) ≤ 1 + Fintype.card V * 2 := by
  unfold expression
  split
  next h => exact (hvar _ le_rfl h).trans (Nat.le_add_right _ _)
  next h =>
    have labels (k : ℕ) (hk : k ∈ Forest.kept (lhs E) (rhs E) (label gap var) (r*t)) :
        Forest.mass (label gap var k) ≤ 2 := by
      obtain ⟨hk, ht⟩ := (Forest.mem_kept _ _ _).mp hk
      have hu : k/r < t := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (by rwa [mul_comm])
      exact (mass_sub _ _).trans (Nat.add_le_add
        (hgap _ hu.le _) (hvar _ hu.le (usesFresh E gap var _ ht)))
    let i := first E h
    have conn := recorded E t (E t i).1 (E t i).2 (first_spec E h)
    exact (mass_sub _ _).trans (Nat.add_le_add (hgap _ le_rfl i)
      (Forest.diff_mass _ _ _ labels conn))

omit [Fintype I] in
/-- Apart from already kept auxiliary edges, a cross-pair expression
requires at most one additional gap from its own batch. -/
theorem expression_local (t : ℕ) :
    ∃ i : Fin r, ∀ j : I, gap t i j = 0 →
      (FreshBatch (relation E t) (E t) → var t j = 0) →
      (∀ k ∈ Forest.kept (lhs E) (rhs E) (label gap var) (r*t), label gap var k j = 0) →
      expression E gap var t j = 0 := by
  by_cases h : FreshBatch (relation E t) (E t)
  · refine ⟨0, fun j _ hv _ => ?_⟩
    simp [expression,h,hv h]
  · refine ⟨first E h,?_⟩
    intro j hj _ hk
    have zero := Forest.untouched (lhs E) (rhs E) (label gap var) j (r*t)
      (fun k lt tk => hk k ((Forest.mem_kept _ _ _).mpr ⟨lt,tk⟩))
    simp [expression,h,hj,zero]

end XYSort.Auxiliary
end

-- Solutions.HeavyExpressions
section
namespace XYSort.Cross
open Finset Signed
open scoped Classical
variable {M n q r K : ℕ} [NeZero r] {tag : Fin M → Fin q}
    {P Q : Fin M → IndexPair n}
namespace Batches
variable (B : Batches tag P Q r K)
theorem degree (k : Fin K)
    (hP : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hQ : ∀ i j, tag i = tag j → Q i = Q j → i = j) (v : Vertex n) :
    (univ.filter fun i => (B.auxPair k i).1 = v).card +
    (univ.filter fun i => (B.auxPair k i).2 = v).card ≤ 2 := by
  have ht (i j) := (B.same_tag k i).trans (B.same_tag k j).symm
  exact complement_degree (P ∘ B.occ k) (Q ∘ B.occ k) (B.b k) (B.c k)
    (fun j => (false,B.b k,j) : Fin n → Vertex n) (fun j => (false,B.c k,j))
    (fun _ _ h => congrArg (fun z => z.2.2) h) (fun _ _ h => congrArg (fun z => z.2.2) h)
    (fun i j h => B.inj k (hP _ _ (ht i j) h)) (fun i j h => B.inj k (hQ _ _ (ht i j) h))
    (fun i j => (B.same_P k i).trans (B.same_P k j).symm)
    (fun i j => (B.same_Q k i).trans (B.same_Q k j).symm) v

section nonempty
variable [NeZero K]
theorem batch_val (k : Fin K) : batch k.val = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

theorem batch_le (k : Fin K) (t : ℕ) (ht : t ≤ k.val) : batch t ≤ k :=
  (Nat.mod_le t K).trans ht

theorem fresh_card
    (hP : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hQ : ∀ i j, tag i = tag j → Q i = Q j → i = j) :
    B.fresh.card * r ≤ 8*n*Nat.log 2 (4*n) := by
  have sub : B.fresh.image Fin.val ⊆ (range K).filter fun t =>
      FreshBatch (Auxiliary.relation B.auxEdges t) (B.auxEdges t) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr k.isLt,(mem_filter.mp hk).2⟩
  have size := Auxiliary.count (T := K) B.auxEdges (fun t _ => B.degree (batch t) hP hQ)
  rw [vertex_card,show 2 * (4*n) = 8*n by ring] at size
  rw [← card_image_of_injective _ Fin.val_injective]
  exact (Nat.mul_le_mul_right r (card_le_card sub)).trans size

omit [NeZero K] in
theorem unit_mass (x : MixedCoord n M K) : Forest.mass (unit x) ≤ 1 := by
  unfold Forest.mass
  rw [sum_eq_single x]
  · simp [unit]
  · intro i _ h; simp [unit,h]
  · simp

omit [NeZero K] in
theorem unit_value (w : MixedCoord n M K → ℝ) (x : MixedCoord n M K) :
    Forest.eval w (unit x) = w x := by
  simp [Forest.eval,unit]

omit [NeZero K] in
/-- The comparison gap is the shared cross sum plus the complementary edge
difference, using positive vertices for both endpoints of the latter. -/
theorem split_gap (a : Input n → ℝ) (k : Fin K) (i : Fin r) :
    gap P Q a (B.occ k i) = B.shared a k +
      (value a (B.auxPair k i).1 - value a (B.auxPair k i).2) := by
  unfold shared term
  rw [← B.same_P k i, ← B.same_Q k i]
  unfold auxPair complementBatch
  cases B.b k <;> cases B.c k <;> simp [value,gap,pairCoord] <;> ring

theorem expr_value (a : Input n → ℝ) (k : Fin K) :
    Forest.eval (mixedWeight P Q a (B.shared a)) (B.expr k) = B.shared a k := by
  have h := Auxiliary.expression_value B.auxEdges B.gapUnit freshVar k.val
    (mixedWeight P Q a (B.shared a)) (value a) (fun t => B.shared a (batch t))
    (by
      intro t _ i
      rw [gapUnit,unit_value]
      exact B.split_gap a (batch t) i)
    (by
      intro t _ _
      rw [freshVar,unit_value]
      rfl)
  rw [batch_val] at h
  exact h

theorem expr_mass (k : Fin K) : Forest.mass (B.expr k) ≤ 1 + 8*n := by
  have h := Auxiliary.expression_mass B.auxEdges B.gapUnit freshVar k.val
    (fun _ _ _ => unit_mass _) (fun _ _ _ => unit_mass _)
  rw [vertex_card,show 4*n*2 = 8*n by ring] at h
  exact h

theorem expr_input (k : Fin K) (x : Input n) :
    B.expr k (.inl (.inl x)) = 0 := by
  apply Auxiliary.expression_support
  · intro u _ i
    simp [gapUnit,unit]
  · intro u _ _
    simp [freshVar,unit]

theorem expr_var (k : Fin K) (x : Fin K) (hx : x ∉ B.fresh) :
    B.expr k (.inl (.inr x)) = 0 := by
  apply Auxiliary.expression_support
  · intro u _ i
    simp [gapUnit,unit]
  · intro u hu hf
    have hne : x ≠ batch u := by
      rintro rfl
      apply hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rwa [show (batch u : Fin K).val = u from Nat.mod_eq_of_lt (hu.trans_lt k.isLt)]
    simp [freshVar,unit,hne]

theorem expr_time (k : Fin K) (j : Fin M) (hj : B.endTime k < j) :
    B.expr k (.inr j) = 0 := by
  apply Auxiliary.expression_support
  · intro u hu i
    have hne := ((B.le_end _ i).trans (B.mono (batch_le k u hu))).trans_lt hj
    simp [gapUnit,unit,hne.ne']
  · intro u _ _
    simp [freshVar,unit]

theorem retained_card : B.retainedGaps.card ≤ 4*n := by
  have h := Forest.kept_count (Auxiliary.lhs B.auxEdges) (Auxiliary.rhs B.auxEdges)
    (Auxiliary.label B.gapUnit freshVar) (r*K)
  rw [vertex_card] at h
  exact card_image_le.trans ((Nat.le_add_right _ _).trans h)

/-- Each expression uses at most one gap besides the gaps from retained
auxiliary edges. Those edges are shared across the entire construction. -/
theorem expr_local (k : Fin K) :
    ∃ j, ∀ i, i ∉ B.retainedGaps → i ≠ j → B.expr k (.inr i) = 0 := by
  obtain ⟨s,hs⟩ := Auxiliary.expression_local B.auxEdges B.gapUnit freshVar k.val
  refine ⟨B.occ k s,?_⟩
  intro i hi hne
  refine hs _ ?_ ?_ ?_
  · simp [gapUnit,unit,batch_val,hne]
  · intro _
    simp [freshVar,unit]
  · intro j hj
    obtain ⟨lt,taken⟩ := (Forest.mem_kept _ _ _).mp hj
    have hmem : j ∈ B.auxKept K :=
      (Forest.mem_kept _ _ _).mpr
        ⟨lt.trans_le (Nat.mul_le_mul_left r k.isLt.le),taken⟩
    have hne' : i ≠ B.edgeTime j :=
      fun h => hi (h.symm ▸ mem_image_of_mem _ hmem)
    unfold edgeTime at hne'
    simp [Auxiliary.label,gapUnit,freshVar,unit,hne']

end nonempty
end Batches
end XYSort.Cross
end

-- Solutions.MixedSystem
section
namespace XYSort.Cross
open Finset Filter Signed Blocks
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {X : RoundTape n}
theorem mixed_size (hn : 16 ≤ n) (h : HeavyOK tag P Q (lightR n) D)
    (vol : selection_size X < volumeLimit n) {G : Finset (Fin M)} (hg : G.card ≤ 12*n) :
    (sources D X).card < sourceLimit n ∧ (sources D X).card + Fintype.card G < n^50 := by
  have cap : (sources D X).card ≤ (selected X).card + D.U.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hr : 0 < lightR n := Nat.succ_pos _
  refine ⟨cap.trans_lt (Nat.add_lt_add_of_lt_of_le ((selected_card X).trans_lt vol)
    ((Nat.le_div_iff_mul_le hr).mpr h.size)),?_⟩
  have h1 : (selected X).card ≤ 2*n := by
    simpa [Input,Fintype.card_prod] using card_le_univ (selected X)
  have h2 : D.U.card ≤ 8*n*(4*n) :=
    (Nat.le_mul_of_pos_right _ hr).trans (h.size.trans
      (Nat.mul_le_mul_left _ (Nat.log_le_self _ _)))
  have h3 := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 4 ≤ 50)
  rw [Fintype.card_coe]
  have h4 : 256*n^2 ≤ n^4 := by
    rw [show n^4 = n^2*n^2 by ring]
    exact Nat.mul_le_mul_right _ ((by decide : 256 ≤ 16^2).trans (Nat.pow_le_pow_left hn 2))
  nlinarith

end XYSort.Cross
end

-- Solutions.SourceLinear
section
namespace XYSort.Cross
open Filter
private theorem root_eighth {n p : ℕ} (hn : 256 ≤ n) (hp : 16 ≤ p) :
    rootCeil n p ^ 8 ≤ n := by
  have ht := (rootCeil_bounds (by omega : 16 ≤ n) (by omega : 8 ≤ p)).2.2.1
  by_cases u : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left u 8).trans hn
  have e : 2 ≤ rootCeil n p - 1 := by omega
  calc
    _ ≤ (2*(rootCeil n p-1))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((rootCeil n p-1)*(rootCeil n p-1))^8 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
    _ = (rootCeil n p-1)^16 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans ht.le

/-- The light and heavy contributions to the source budget are each at most
    n for all sufficiently large n. -/
theorem source_two_le : ∀ᶠ n : ℕ in atTop, sourceLimit n ≤ 2*n := by
  filter_upwards [eventually_ge_atTop 256, eventually_polylog (160^4*16) 8 (by positivity),
    eventually_polylog 256 2 (by positivity)] with n hn hp hs
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl := Nat.log_le_clog 2 (4*n)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount; omega
  obtain ⟨hr1, _, hr2⟩ := lightR_range (show 0 < n by omega)
  have hh : Hpar n ^ 8 ≤ n := root_eighth hn (by decide : 16 ≤ 1000)
  have vol : volumeLimit n ≤ n := by
    unfold volumeLimit
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ ≤ (32*(5*ell n)*ell n*lightR n*(Hpar n)^2)^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)))) _
      _ = (160^4*(ell n)^8)*((lightR n)^2)^2*(Hpar n)^8 := by ring
      _ ≤ (160^4*(ell n)^8)*(4*n)^2*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 _)) hh
      _ = ((160^4*16)*(ell n)^8)*n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hp
      _ = n^4 := by ring
  have sm : 8 * Nat.log 2 (4*n) ≤ lightR n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ (16*ell n)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 256*(ell n)^2 := by ring
      _ ≤ n := hs
      _ ≤ _ := hr1
  have hdiv : 8*n*Nat.log 2 (4*n) / lightR n ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < lightR n from Nat.succ_pos _)
    exact (Nat.div_mul_le_self _ _).trans (by
      rw [Nat.mul_comm 8, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ sm)
  unfold sourceLimit
  omega

end XYSort.Cross
end

-- Solutions.PivotHeight
section
namespace XYSort.Blocks
open Matrix
/-- Bit bound for the common denominator and all numerator entries of
the pivot inverse. Replacing a row by a unit vector preserves the entry
bound, so the same determinant estimate applies to every cofactor. -/
theorem pivot_height {κ : Type} [Fintype κ] [DecidableEq κ] {n q : ℕ}
    (hn : 2 ≤ n) (hκ : Fintype.card κ ≤ q) (hq : q ≤ n^50)
    (U : Matrix κ κ ℤ) (hu : ∀ i j, (U i j).natAbs ≤ n^50) :
    U.det.natAbs ≤ 2^(100*q*ell n) ∧
    ∀ i j, (U.adjugate i j).natAbs ≤ 2^(100*q*ell n) := by
  have hpow : n ≤ 2^ell n :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have bound (A : Matrix κ κ ℤ) (hA : ∀ i j, (A i j).natAbs ≤ n^50) :
      A.det.natAbs ≤ 2^(100*q*ell n) := by
    calc
      A.det.natAbs ≤ n^(100*Fintype.card κ) :=
        Claim55.det_nat_bound hn (hκ.trans hq) A hA
      _ ≤ n^(100*q) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 100 hκ)
      _ ≤ (2^ell n)^(100*q) := Nat.pow_le_pow_left hpow _
      _ = _ := by rw [← pow_mul,Nat.mul_comm (ell n)]
  refine ⟨bound U hu,?_⟩
  intro i j
  rw [adjugate_apply]
  apply bound
  intro k l
  rw [updateRow_apply,Pi.single_apply]
  split
  · split
    · exact Nat.one_le_pow _ _ (by omega)
    · exact Nat.zero_le _
  · exact hu k l

end XYSort.Blocks
end

-- Solutions.PrefixHash
section
namespace XYSort.PrefixHash
open Finset Filter
variable {D M n : ℕ} {P : Finset ℕ}
/-- Distinct prime factors of a nonzero D-bit number contribute at least
a factor of two each. -/
theorem prime_factor_count {v : ℕ} (hv : 0 < v) (hd : v < 2^D) :
    v.primeFactors.card ≤ D := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _ ∈ v.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ v.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ v := Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
    _ ≤ _ := hd.le

/-- The full prime power dividing the central binomial coefficient is at
most 2m for each prime. The coefficient itself is at least 2^m. -/
private theorem central_count {m L : ℕ} (hm : 4 ≤ m) (hL : 2*m ≤ 2^L) :
    m ≤ L * (Nat.centralBinom m).primeFactors.card := by
  have hm' : 0 < 2*m := by omega
  have low : 2^m ≤ Nat.centralBinom m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
    calc
      2^m * 2^m = 4^m := by rw [← mul_pow]; rfl
      _ ≤ m * Nat.centralBinom m := (Nat.four_pow_lt_mul_centralBinom m hm).le
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ _ := low
    _ = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero m)
    _ ≤ ∏ _ ∈ (Nat.centralBinom m).primeFactors, 2^L := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact (Nat.pow_factorization_choose_le hm').trans hL
    _ = _ := by rw [prod_const,pow_mul]

/-- A concrete interval lower bound, obtained from the central binomial
coefficient without a prime number theorem. Primes below n account for at
most n of its distinct factors. -/
theorem prime_list_lower (hn : 8 ≤ n) (hlarge : 144 * (ell n)^2 ≤ n) :
    n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  let u := Nat.sqrt (n^3)
  let m := u / 2
  have hn0 : 0 < n := by omega
  have hu : n ≤ u := Nat.le_sqrt.mpr
    (by rw [← sq]; exact Nat.pow_le_pow_right hn0 (by decide))
  have hm : 4 ≤ m := by unfold m; omega
  have hmu : 2*m ≤ u := Nat.mul_div_le _ _
  have htop : u ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [sq u,pow_two (n^2),← pow_add]
    exact (Nat.sqrt_le _).trans (Nat.pow_le_pow_right hn0 (by decide))
  have hell : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have hcnt : m ≤ 2*ell n * (Nat.centralBinom m).primeFactors.card := by
    apply central_count hm
    rw [Nat.mul_comm 2 (ell n),pow_mul]
    exact (hmu.trans htop).trans (Nat.pow_le_pow_left hell 2)
  have sub : (Nat.centralBinom m).primeFactors ⊆ range n ∪ primes n := by
    intro p hp
    by_cases h : p < n
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨pp,pd,hz⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ≤ 2*m := by
      by_contra! hlt
      have pos := pp.factorization_pos_of_dvd hz pd
      rw [Nat.centralBinom_eq_two_mul_choose,Nat.factorization_choose_eq_zero_of_lt hlt] at pos
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt h,hle.trans hmu⟩,pp⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  have bound : m ≤ 2*ell n*(n+(primes n).card) := hcnt.trans (Nat.mul_le_mul_left _ hc)
  have absorb : 12*ell n*n ≤ u := by
    apply Nat.le_sqrt.mpr
    calc
      _ = 144*(ell n)^2*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ hlarge
      _ = _ := by ring
  have hs : u+1 ≤ 3*m := by unfold m at *; omega
  have enough : u+1 ≤ 12 * ell n * (primes n).card := by
    linarith only [hs,absorb,bound]
  exact (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left enough _)

theorem eventually_prime_list_lower :
    ∀ᶠ n : ℕ in atTop, n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  filter_upwards [eventually_ge_atTop 8,eventually_polylog 144 2 (by decide)] with n hn he
  exact prime_list_lower hn he

theorem eventually_primes_nonempty : ∀ᶠ n : ℕ in atTop, (primes n).Nonempty := by
  filter_upwards [eventually_prime_list_lower,eventually_ge_atTop 1] with n hp hn
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
  exact (Nat.pow_pos (show 0 < n by omega)).not_ge hp

end XYSort.PrefixHash
end

-- Solutions.PrimeSelect
section
namespace XYSort.RAM.WT
open Finset MS
variable {n B : ℕ}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem primeSelect_safe : ClockSafe primeSelectCmd := by unfold ClockSafe; decide +kernel

theorem primeSelect_det : ClockDeterministic primeSelectCmd := by
  unfold ClockDeterministic
  decide +kernel

end XYSort.RAM.WT
end

-- Solutions.PrimeLaw
section
namespace XYSort.RAM.WT
open Finset PrefixHash
variable {n B : ℕ}
private theorem prime_sq_bound (hn : 1 < n) (p : primes n) : p.val < n^2 := by
  apply (mem_Icc.mp (mem_filter.mp p.property).1).2.trans_lt
  rw [Nat.sqrt_lt,← pow_add]
  exact Nat.pow_lt_pow_right hn (by decide)

private theorem swap_lt (hn : 1 < n) (p q : primes n) (a : ℕ) :
    Equiv.swap p.val q.val (a % n^2) < n^2 := by
  rw [Equiv.swap_apply_def]
  split
  · exact prime_sq_bound hn q
  split
  · exact prime_sq_bound hn p
  · exact Nat.mod_lt _ (by positivity)

private theorem swap_below (hn : 1 < n) (p q : primes n) (a : Fin B)
    (ha : a.val < (B-1)/n^2*n^2) :
    n^2*(a.val/n^2) + Equiv.swap p.val q.val (a.val % n^2) < (B-1)/n^2*n^2 := by
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < n^2)).mpr ha
  have le := Nat.mul_le_mul_left (n^2) (show a.val/n^2+1 ≤ (B-1)/n^2 from h)
  rw [Nat.mul_succ,Nat.mul_comm (n^2) ((B-1)/n^2)] at le
  exact (Nat.add_lt_add_left (swap_lt hn p q _) _).trans_le le

/-- Exchange p and q independently in every complete block below the cutoff.
The unused end of the alphabet is fixed pointwise. -/
private def swapWord (hn : 1 < n) (p q : primes n) (a : Fin B) : Fin B :=
  if h : a.val < (B-1)/n^2*n^2 then
    ⟨n^2*(a.val/n^2) + Equiv.swap p.val q.val (a.val % n^2),by
      have hd := Nat.mul_div_le (B-1) (n^2)
      rw [Nat.mul_comm] at hd
      have hi := swap_below hn p q a h
      omega⟩
  else a

private theorem swap_spec (hn : 1 < n) (p q : primes n) (a : Fin B)
    (ha : a.val < (B-1)/n^2*n^2) :
    (swapWord hn p q a).val < (B-1)/n^2*n^2 ∧
    (swapWord hn p q a).val / n^2 = a.val / n^2 ∧
    (swapWord hn p q a).val % n^2 = Equiv.swap p.val q.val (a.val % n^2) := by
  rw [swapWord,dif_pos ha]
  refine ⟨swap_below hn p q a ha,?_,?_⟩
  · simp only [Nat.mul_add_div (by positivity : 0 < n^2),Nat.div_eq_of_lt (swap_lt hn p q a.val),
      add_zero]
  · simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (swap_lt hn p q a.val)]

private theorem swap_involution (hn : 1 < n) (p q : primes n) :
    Function.Involutive (swapWord (B:=B) hn p q) := by
  intro a
  by_cases ha : a.val < (B-1)/n^2*n^2
  · obtain ⟨h,d,r⟩ := swap_spec hn p q a ha
    apply Fin.ext
    rw [swapWord,dif_pos h]
    simp only [d,r,Equiv.swap_apply_self,Nat.div_add_mod]
  · simp only [swapWord,dif_neg ha]

private def swapGroup (hn : 1 < n) (p q : primes n) : Equiv.Perm (Fin n → Fin B) :=
  Equiv.arrowCongr (Equiv.refl _) (swap_involution hn p q).toPerm

private theorem swap_indices (hn : 1 < n) (p q : primes n) (W : Fin n → Fin B) :
    primeIndices (swapGroup hn p q W) = primeIndices W := by
  ext i
  simp only [primeIndices,mem_filter,mem_univ,true_and]
  change ((swapWord hn p q (W i)).val < _ ∧ (swapWord hn p q (W i)).val % _ ∈ _) ↔ _
  by_cases hi : (W i).val < (B-1)/n^2*n^2
  · obtain ⟨h,_,r⟩ := swap_spec hn p q (W i) hi
    simp only [h,hi,true_and,r,Equiv.swap_apply_def]
    split
    next e => rw [e]; exact iff_of_true q.property p.property
    split
    next e => rw [e]; exact iff_of_true p.property q.property
    · rfl
  · rw [swapWord,dif_neg hi]

def choiceFiber (B : ℕ) (p : primes n) : Finset (Fin n → Fin B) :=
  univ.filter fun W => (primeIndices W).Nonempty ∧ primeChoice W = p.val

theorem mem_choiceFiber {W : Fin n → Fin B} {p : primes n} :
    W ∈ choiceFiber B p ↔ (primeIndices W).Nonempty ∧ primeChoice W = p.val := by
  simp [choiceFiber]

theorem primeChoice_mem {W : Fin n → Fin B} (h : (primeIndices W).Nonempty) :
    primeChoice W ∈ primes n := by
  rw [primeChoice,dif_pos h]
  exact (mem_filter.mp ((primeIndices W).max'_mem h)).2.2

/-- Exchanging two primes preserves the last accepted index. -/
theorem choiceFiber_equal (hn : 1 < n) (B : ℕ) (p q : primes n) :
    (choiceFiber B p).card = (choiceFiber B q).card := by
  apply card_equiv (swapGroup hn p q)
  intro W
  rw [mem_choiceFiber,mem_choiceFiber]
  unfold primeChoice
  rw [swap_indices]
  by_cases h : (primeIndices W).Nonempty
  · let i := (primeIndices W).max' h
    have hi : (W i).val < (B-1)/n^2*n^2 := (mem_filter.mp ((primeIndices W).max'_mem h)).2.1
    simp only [h,true_and,dif_pos]
    change (W i).val % n^2 = p.val ↔ (swapWord hn p q (W i)).val % n^2 = q.val
    rw [(swap_spec hn p q (W i) hi).2.2]
    have inj := (Equiv.swap p.val q.val).injective.eq_iff (a := (W i).val % n^2) (b := p.val)
    rw [Equiv.swap_apply_left] at inj
    exact inj.symm
  · simp [h]

/-- Uniformity conditioned on acceptance, in a form that also handles
an alphabet too small to contain any complete block. -/
theorem choiceFiber_card (hn : 1 < n) (B : ℕ) (p : primes n) :
    (primes n).card * (choiceFiber B p).card =
    (univ.filter fun W : Fin n → Fin B => (primeIndices W).Nonempty).card := by
  have union : (univ.filter fun W : Fin n → Fin B => (primeIndices W).Nonempty) =
      univ.biUnion (fun q : primes n => choiceFiber B q) := by
    ext W
    rw [mem_biUnion,mem_filter]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨⟨primeChoice W,primeChoice_mem h⟩,mem_univ _,mem_choiceFiber.mpr ⟨h,rfl⟩⟩
    · rintro ⟨q,_,h⟩
      exact ⟨mem_univ _,(mem_choiceFiber.mp h).1⟩
  rw [union,card_biUnion]
  · have eq : ∀ q : primes n, (choiceFiber B q).card = (choiceFiber B p).card :=
      fun q => choiceFiber_equal hn B q p
    simp only [eq,sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
  · intro q _ r _ neq
    apply disjoint_left.mpr
    intro W hq hr
    exact neq (Subtype.ext ((mem_choiceFiber.mp hq).2.symm.trans (mem_choiceFiber.mp hr).2))

/-- The preimage of a prime-tape event, restricted to tapes where
every group has an accepted word. -/
def primeEvent (B : ℕ) (bad : Finset (Tape (primes n))) :
    Finset (Fin 40 → Fin n → Fin B) :=
  bad.biUnion fun x => Fintype.piFinset (fun i => choiceFiber B (x i))

theorem primeEvent_card (hn : 1 < n) (B : ℕ) (p : primes n) (bad : Finset (Tape (primes n))) :
    (primeEvent B bad).card = bad.card * (choiceFiber B p).card ^ 40 := by
  unfold primeEvent
  rw [card_biUnion]
  · have eq : ∀ q : primes n, (choiceFiber B q).card = (choiceFiber B p).card :=
      fun q => choiceFiber_equal hn B q p
    simp only [Fintype.card_piFinset,eq,prod_const,card_univ,Fintype.card_fin,sum_const,smul_eq_mul]
  · intro x _ y _ neq
    apply disjoint_left.mpr
    intro W hx hy
    apply neq
    funext i
    exact Subtype.ext ((mem_choiceFiber.mp (Fintype.mem_piFinset.mp hx i)).2.symm.trans
      (mem_choiceFiber.mp (Fintype.mem_piFinset.mp hy i)).2)

theorem primeEvent_bound (hn : 1 < n) (hb : 0 < B) (hp : (primes n).Nonempty)
    (bad : Finset (Tape (primes n))) :
    ((primeEvent B bad).card:ℝ) / Fintype.card (Fin 40 → Fin n → Fin B) ≤
    (bad.card:ℝ) / Fintype.card (Tape (primes n)) := by
  obtain ⟨a,ha⟩ := hp
  let p : primes n := ⟨a,ha⟩
  have : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  have : Nonempty (primes n) := ⟨p⟩
  have hw : 0 < (Fintype.card (Fin 40 → Fin n → Fin B):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hx : 0 < (Fintype.card (Tape (primes n)):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_div_iff₀ hw hx).mpr
  have count : (primeEvent B bad).card * Fintype.card (Tape (primes n)) ≤
      bad.card * Fintype.card (Fin 40 → Fin n → Fin B) := by
    rw [primeEvent_card hn B p,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_fin,Nat.mul_assoc,Nat.mul_comm (_ ^ 40),
      ← mul_pow,choiceFiber_card hn B p]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_univ _) _)
  exact_mod_cast count

/-- Any bad event for forty independent uniform prime choices lifts to
an event on the actual random words. The only additional error is that
some block of n trials contains no acceptable word. -/
theorem primeTape_law (hn : 1 < n) (hb : 0 < B) (hp : (primes n).Nonempty)
    (bad : Finset (Tape (primes n))) {ε δ : ℝ}
    (miss : ((univ.filter fun W : Fin 40 → Fin n → Fin B =>
      ∃ i, ¬ (primeIndices (W i)).Nonempty).card : ℝ) /
        Fintype.card (Fin 40 → Fin n → Fin B) ≤ ε)
    (prob : (bad.card:ℝ) / Fintype.card (Tape (primes n)) ≤ δ) :
    ∃ fail : Finset (Fin 40 → Fin n → Fin B),
      (fail.card : ℝ) / Fintype.card (Fin 40 → Fin n → Fin B) ≤ ε+δ ∧
      ∀ W ∉ fail, ∃ x : Tape (primes n), x ∉ bad ∧
        ∀ i, (primeIndices (W i)).Nonempty ∧ primeChoice (W i) = (x i).val := by
  let empty := univ.filter fun W : Fin 40 → Fin n → Fin B => ∃ i, ¬ (primeIndices (W i)).Nonempty
  refine ⟨empty ∪ primeEvent B bad,?_,?_⟩
  · have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le empty (primeEvent B bad))
    rw [Nat.cast_add] at h
    refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
    rw [add_div]
    exact add_le_add miss ((primeEvent_bound hn hb hp bad).trans prob)
  · intro W hw
    have accept (i : Fin 40) : (primeIndices (W i)).Nonempty := by
      by_contra h
      exact hw (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,i,h⟩))
    let x : Tape (primes n) := fun i => ⟨primeChoice (W i),primeChoice_mem (accept i)⟩
    refine ⟨x,?_,fun i => ⟨accept i,rfl⟩⟩
    intro hx
    exact hw (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,
      Fintype.mem_piFinset.mpr fun i => mem_choiceFiber.mpr ⟨accept i,rfl⟩⟩))

end XYSort.RAM.WT
end

-- Solutions.PrimeTrial
section
namespace XYSort
open Finset
open scoped Classical
variable {ι α : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [DecidableEq α]
theorem fiber_fraction (i : ι) (f : X i → α) (d : α) :
    ((univ.filter fun w : ∀ j, X j => f (w i) ≠ d).card:ℝ) / Fintype.card (∀ j, X j) =
    ((univ.filter fun w => f w ≠ d).card:ℝ) / Fintype.card (X i) := by
  let Y := ∀ j : {j // j ≠ i}, X j
  let e := Equiv.piSplitAt i X
  have cnt : (univ.filter fun w : ∀ j, X j => f (w i) ≠ d).card =
      (univ.filter fun w => f w ≠ d).card * Fintype.card Y := by
    rw [card_filter,card_filter,sum_mul]
    refine (Equiv.sum_comp e (fun w => if f w.1 ≠ d then (1:ℕ) else 0)).trans ?_
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    change (∑ _x : Y, if f w ≠ d then (1:ℕ) else 0) = _
    simp only [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_comm _ _
  have pos : (Fintype.card Y:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [cnt,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ pos

end XYSort
end

-- Solutions.PrimeMiss
section
namespace XYSort.RAM.WT
open Finset Filter PrefixHash
variable {n B : ℕ}
/-- Whole blocks of length n² give a distinct valid word for every
pair consisting of a block index and a prime in the sampling interval. -/
private theorem valid_word_count (hn : 2 ≤ n) (B : ℕ) :
    (primes n).card * ((B-1)/n^2) ≤
      (univ.filter fun x : Fin B => x.val < (B-1)/n^2*n^2 ∧
        x.val % n^2 ∈ primes n).card := by
  have hn' : 0 < n := by omega
  have htop : Nat.sqrt (n^3) < n^2 := by
    apply (Nat.pow_lt_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [sq (Nat.sqrt _),← pow_mul]
    exact (Nat.sqrt_le _).trans_lt (Nat.pow_lt_pow_right hn (by decide))
  let A := ↥(primes n) × Fin ((B-1)/n^2)
  have small (z : A) : z.1.val < n^2 :=
    (mem_Icc.mp (mem_filter.mp z.1.property).1).2.trans_lt htop
  have fits (z : A) : z.1.val + z.2.val * n^2 < (B-1)/n^2*n^2 := by
    have step := Nat.mul_le_mul_right (n^2) (show z.2.val+1 ≤ (B-1)/n^2 from z.2.isLt)
    rw [Nat.succ_mul] at step
    have := small z
    omega
  let f : A → Fin B := fun z =>
    ⟨z.1.val + z.2.val * n^2,(fits z).trans_le
      ((Nat.div_mul_le_self (B-1) _).trans (Nat.sub_le _ _))⟩
  have rem (z : A) : (f z).val % n^2 = z.1.val :=
    (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt (small z))
  have quo (z : A) : (f z).val / n^2 = z.2.val := by
    change (z.1.val + z.2.val * n^2) / n^2 = _
    rw [Nat.add_mul_div_right _ _ (by positivity : 0 < n^2),
      Nat.div_eq_of_lt (small z),zero_add]
  rw [show (primes n).card * ((B-1)/n^2) = (univ : Finset A).card by
    simp [A,Fintype.card_prod]]
  apply card_le_card_of_injOn f
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _,fits z,(rem z).symm ▸ z.1.property⟩
  · intro x _ y _ h
    exact Prod.ext (Subtype.ext ((rem x).symm.trans (h ▸ rem y)))
      (Fin.ext ((quo x).symm.trans (h ▸ quo y)))

private theorem prime_supply (hn : 2 ≤ n)
    (hp : n^3 ≤ (12 * ell n * (primes n).card)^2)
    (hl : (12*36)^2 * (ell n)^4 ≤ n) :
    36 * ell n * n ≤ (primes n).card := by
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 12 * ell n)
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  calc
    _ = (12*36)^2 * (ell n)^4 * n^2 := by ring
    _ ≤ n * n^2 := Nat.mul_le_mul_right _ hl
    _ = n^3 := by ring
    _ ≤ _ := hp

private theorem prime_group_miss (hn : 2 ≤ n) (hB : n^4+3 ≤ B)
    (hp : 36 * ell n * n ≤ (primes n).card) :
    ((univ.filter fun W : Fin n → Fin B => ¬ (primeIndices W).Nonempty).card : ℝ) /
      Fintype.card (Fin n → Fin B) ≤ 1 / (n:ℝ)^9 := by
  have np : 0 < n := by omega
  have bp : 0 < B := by omega
  let : NeZero B := ⟨bp.ne'⟩
  let valid := fun (_ : Fin n) (x : Fin B) =>
    x.val < (B-1)/n^2*n^2 ∧ x.val % n^2 ∈ primes n
  let C := (univ.filter fun x : Fin B => x.val < (B-1)/n^2*n^2 ∧
    x.val % n^2 ∈ primes n).card
  have half : B ≤ 2 * ((B-1)/n^2*n^2) := by
    have big : 2*n^2 ≤ n^4 := by
      rw [show n^4 = n^2 * n^2 by ring]
      exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) n))
    have h : B-1 < (B-1)/n^2*n^2 + n^2 := Nat.lt_div_mul_add (by positivity)
    omega
  have many : 18 * ell n * B ≤ n * C := by
    calc
      _ ≤ 18 * ell n * (2 * ((B-1)/n^2*n^2)) := Nat.mul_le_mul_left _ half
      _ = n * (36 * ell n * n * ((B-1)/n^2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hp).trans (valid_word_count hn B))
  have mass : 18 * (ell n:ℝ) ≤
      ∑ i, ((univ.filter (valid i)).card : ℝ) / Fintype.card (Fin B) := by
    change _ ≤ ∑ _ : Fin n, (C:ℝ) / Fintype.card (Fin B)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_fin,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast many
  have tail := comparison_tail valid 0 _ mass
  have sub : (univ.filter fun W : Fin n → Fin B => ¬ (primeIndices W).Nonempty) ⊆
      (univ.filter fun W : Fin n → Fin B => (univ.filter fun i => valid i (W i)).card ≤ 0) := by
    intro W hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (primeIndices W).card ≤ 0
    rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hw).2,card_empty]
  apply le_trans (b := Real.exp ((↑(0:ℕ):ℝ) - 18 * ell n / 2))
  · apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    exact (Nat.cast_le.mpr (card_le_card sub)).trans tail
  · rw [one_div,← Real.exp_log (pow_pos (by positivity : (0:ℝ) < n) 9),
      ← Real.exp_neg,Real.log_pow,Real.exp_le_exp]
    push_cast
    linarith only [(parameter_bounds hn).2.2.2]

/-- Each of the forty groups scans n independent words. The event of
having to use the nonprime fallback in even one group costs at most n⁻⁸. -/
theorem eventually_prime_miss :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, n^4+3 ≤ B →
      ((univ.filter fun W : Fin 40 → Fin n → Fin B =>
        ∃ i, ¬ (primeIndices (W i)).Nonempty).card : ℝ) /
        Fintype.card (Fin 40 → Fin n → Fin B) ≤ 1 / (n:ℝ)^8 := by
  filter_upwards [eventually_ge_atTop 40, eventually_prime_list_lower,
    eventually_polylog ((12*36)^2) 4 (by positivity)] with n hn hp hl
  intro B hB
  have n2 : 2 ≤ n := by omega
  have np : 0 < n := by omega
  have bp : 0 < B := by omega
  let : NeZero B := ⟨bp.ne'⟩
  let T := Fin 40 → Fin n → Fin B
  let bad := fun i : Fin 40 => univ.filter fun W : T => ¬ (primeIndices (W i)).Nonempty
  have one (i : Fin 40) : ((bad i).card:ℝ) / Fintype.card T ≤ 1 / (n:ℝ)^9 := by
    have e := fiber_fraction (X := fun _ : Fin 40 => Fin n → Fin B)
      i (fun w => decide (primeIndices w).Nonempty) true
    have t := prime_group_miss n2 hB (prime_supply n2 hp hl)
    simp only [ne_eq,decide_eq_true_eq] at e
    exact e.le.trans t
  have sub : (univ.filter fun W : T => ∃ i, ¬ (primeIndices (W i)).Nonempty) ⊆
      univ.biUnion bad := by
    intro W hw
    obtain ⟨hu,i,hi⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hu,hi⟩⟩
  have cnt := (card_le_card sub).trans card_biUnion_le
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr cnt) (by positivity)).trans
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply (sum_le_sum (fun i _ => one i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show (n:ℝ)^9 = n * (n:ℝ)^8 by ring]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

end XYSort.RAM.WT
end

-- Solutions.ModularBasis
section
namespace XYSort.Blocks
open Finset Matrix
variable {M q n : ℕ} {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
/-- An adjugate column annihilating earlier rows annihilates their span. -/
private theorem annihilate_span {p : ℕ} [Fact p.Prime]
    (c : P → Fin q) (a : P → ZMod p) (S : Set (Fin q → ZMod p))
    (hz : ∀ x ∈ S, ∑ k : P, x (c k) * a k = 0)
    (x : Fin q → ZMod p) (hx : x ∈ Submodule.span (ZMod p) S) :
    ∑ k : P, x (c k) * a k = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hz x h
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply,add_mul,sum_add_distrib,hx,hy,add_zero]
  | smul b x _ hx => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hx,mul_zero]

/-- A single nonzero integer controls the entire greedy pivot scan.
Modulo any prime avoiding this integer, the same rows are selected. -/
theorem modular_basis (h : PivotBasis (ratRows g) good P α)
    (hn : 2 ≤ n) (hq : q ≤ n^50)
    (hg : ∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^50) :
    ∃ z : ℕ, 0 < z ∧ z ≤ 2^(100*q*ell n) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], ¬ p ∣ z → ∀ t ∈ good,
      t ∈ P ↔ (fun j => (g t j : ZMod p)) ∉ Submodule.span (ZMod p)
        ((fun i j => (g i j : ZMod p)) '' ↑(P.filter fun j => j < t)) := by
  obtain ⟨c,hu,_⟩ := pivot_inverse h
  let U := Matrix.of (fun i j : P => g i (c j))
  have nz : U.det ≠ 0 := by
    have hd : (U.det : ℝ) ≠ 0 := by
      rw [Int.cast_det]
      exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero
    exact fun he => hd (by rw [he,Int.cast_zero])
  have hp : Fintype.card P ≤ q := by rw [Fintype.card_coe]; exact h.size
  have bound := (pivot_height hn hp hq U (fun i j => hg _ (h.subset i.property) (c j))).1
  let V (t : Fin M) (j : P) := ∑ k : P, g t (c k) * U.adjugate k j
  have dual (i j : P) : V i j = if i = j then U.det else 0 := by
    have e := congrArg (fun A : Matrix P P ℤ => A i j) (mul_adjugate U)
    simpa only [U,V,of_apply,mul_apply,Matrix.smul_apply,smul_eq_mul,one_apply,mul_ite,mul_one,mul_zero]
      using e
  refine ⟨U.det.natAbs,Int.natAbs_pos.mpr nz,bound,?_⟩
  intro p inst avoid t ht
  have hd : (U.det : ZMod p) ≠ 0 := by
    rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  let row (i : Fin M) (j : Fin q) := (g i j : ZMod p)
  let S := row '' (↑(P.filter fun j => j < t) : Set (Fin M))
  change t ∈ P ↔ row t ∉ Submodule.span (ZMod p) S
  constructor
  · intro htp hm
    let j : P := ⟨t,htp⟩
    have hz : ∀ x ∈ S, ∑ k : P, x (c k) * (U.adjugate k j : ZMod p) = 0 := by
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨hip,hit⟩ := mem_filter.mp hi
      have ne : (⟨i,hip⟩ : P) ≠ j := fun e => hit.ne (congrArg Subtype.val e)
      have e := dual ⟨i,hip⟩ j
      rw [if_neg ne] at e
      simpa only [V,row,Int.cast_sum,Int.cast_mul,Int.cast_zero] using
        congrArg (Int.cast : ℤ → ZMod p) e
    have bad := annihilate_span c (fun k => (U.adjugate k j : ZMod p)) S hz _ hm
    have e : (V j j : ZMod p) = 0 := by
      simpa only [V,row,Int.cast_sum,Int.cast_mul] using bad
    rw [dual,if_pos rfl] at e
    exact hd e
  · intro hnot
    by_contra htp
    have expansion (i : Fin q) : (g t i : ℚ) = ∑ j : P, α t j * (g j i : ℚ) := by
      rw [sum_coe_sort P (fun j => α t j * (g j i : ℚ))]
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ratRows]
        using congrFun (h.expansion t ht).symm i
    have coeff (j : P) : (V t j : ℚ) = α t j * (U.det : ℚ) := by
      calc
        _ = ∑ i : P, α t i * (V i j : ℚ) := by
          simp only [V,Int.cast_sum,Int.cast_mul,expansion,sum_mul,mul_sum,mul_assoc]
          rw [sum_comm]
        _ = _ := by simp [dual]
    have clear (i : Fin q) : U.det * g t i = ∑ j : P, V t j * g j i := by
      apply (Int.cast_injective (α := ℚ))
      simp only [Int.cast_sum,Int.cast_mul,coeff,expansion,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have he : (U.det : ZMod p) • row t = ∑ j : P, (V t j : ZMod p) • row j := by
      funext i
      simpa only [row,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Int.cast_mul,Int.cast_sum] using
        congrArg (Int.cast : ℤ → ZMod p) (clear i)
    have hm : (U.det : ZMod p) • row t ∈ Submodule.span (ZMod p) S := by
      rw [he]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j.val < t
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.val,mem_filter.mpr
          ⟨j.property,hj⟩,rfl⟩)
      have late : t < j.val :=
        lt_of_le_of_ne (le_of_not_gt hj) (fun e => htp (e.symm ▸ j.property))
      have e := coeff j
      rw [h.causal t j (Or.inr late),zero_mul] at e
      have zero : V t j = 0 := by exact_mod_cast e
      rw [zero,Int.cast_zero,zero_smul]
      exact Submodule.zero_mem _
    apply hnot
    have done := Submodule.smul_mem _ (U.det : ZMod p)⁻¹ hm
    rwa [smul_smul,inv_mul_cancel₀ hd,one_smul] at done

end XYSort.Blocks
end

-- Solutions.PivotTests
section
namespace XYSort
open Finset Module
variable {m q : ℕ} {K : Type} [Field K]
/-- A row outside the earlier span admits an orthogonal witness with product one. -/
theorem independent_row_witness (g : Fin m → Fin q → K) (P : Finset (Fin m)) (t : Fin m)
    (h : g t ∉ Submodule.span K (g '' ↑P)) :
    ∃ w : orthogonalRows g P, ∑ i, g t i * w.val i = 1 := by
  let S := Submodule.span K (g '' ↑P)
  obtain ⟨f,hf,ht⟩ := (0 : S →ₗ[K] K).exists_extend_of_notMem h 1
  let e := Pi.basisFun K (Fin q)
  let w (i : Fin q) := f (e i)
  have eq (a : Fin q → K) : ∑ i, a i * w i = f a := by
    simpa [w,e,map_sum] using congrArg f (e.sum_repr a)
  have hw : w ∈ orthogonalRows g P := by
    intro j hj
    have hj' : g j ∈ S := Submodule.subset_span ⟨j,hj,rfl⟩
    exact (eq _).trans (LinearMap.congr_fun hf ⟨g j,hj'⟩)
  exact ⟨⟨w,hw⟩,(eq _).trans ht⟩

end XYSort
end

-- Solutions.PivotMajority
section
namespace XYSort
open Finset
variable {α : Type} [DecidableEq α]
theorem majority40_eq_some_iff (f : Fin 40 → α) (a : α) :
    majority40 f = some a ↔ (univ.filter (fun i => f i ≠ a)).card < 20 := by
  have total := card_filter_add_card_filter_not (s := univ) (fun i => f i = a)
  rw [card_univ,Fintype.card_fin] at total
  change (univ.filter (fun i => f i = a)).card + (univ.filter (fun i => f i ≠ a)).card = 40 at total
  constructor
  · intro h
    unfold majority40 at h
    have good := List.find?_some h
    simp only [decide_eq_true_eq] at good
    omega
  · intro h
    have good : 20 < (univ.filter (fun i => f i = a)).card := by omega
    cases eq : majority40 f with
    | none =>
      obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt good)
      have mem : a ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i,(mem_filter.mp hi).2⟩
      exact (List.find?_eq_none.mp eq a mem (decide_eq_true good)).elim
    | some b =>
      unfold majority40 at eq
      have hb := List.find?_some eq
      simp only [decide_eq_true_eq] at hb
      by_cases he : b = a
      · rw [he]
      have sub : univ.filter (fun i => f i = b) ⊆ univ.filter (fun i => f i ≠ a) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,fun ha => he ((mem_filter.mp hi).2.symm.trans ha)⟩
      exact (not_lt.mpr (card_le_card sub) (h.trans hb)).elim

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
omit [Nonempty Ω] in
private theorem half_fail_count {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hι : Fintype.card ι = 2*k) (f : Ω → α) (correct : α)
    (fail : Finset (ι → Ω))
    (prop : ∀ x ∈ fail, k ≤ (univ.filter (fun i => f (x i) ≠ correct)).card) :
    fail.card ≤ 2^(2*k) * ((univ.filter (fun i => f i ≠ correct)).card^k * (Fintype.card Ω)^k) := by
  classical
  let B := univ.filter (fun i => f i ≠ correct)
  let S := (univ : Finset ι).powersetCard k
  let E := fun T : Finset ι =>
    Fintype.piFinset (fun i => if i ∈ T then B else univ)
  have sub : fail ⊆ S.biUnion E := by
    intro x hx
    obtain ⟨T,ht,size⟩ := exists_subset_card_eq (prop x hx)
    refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,size⟩,
      Fintype.mem_piFinset.mpr fun i => ?_⟩
    split
    · rename_i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (ht hi)).2⟩
    · exact mem_univ _
  have cardE (T) (ht : T ∈ S) : (E T).card = B.card^k * (Fintype.card Ω)^k := by
    have ht' := (mem_powersetCard.mp ht).2
    have total := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ T)
    rw [filter_mem_eq_inter,univ_inter,ht',card_univ,hι] at total
    have hc : (univ.filter (fun i => i ∉ T)).card = k := by omega
    unfold E
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_univ]
    rw [prod_ite,prod_const,prod_const,filter_mem_eq_inter,univ_inter,ht',hc]
  have cardS : S.card ≤ 2^(2*k) := by
    have t : S ⊆ (univ : Finset ι).powerset :=
      fun T _ => mem_powerset.mpr (subset_univ T)
    simpa only [card_powerset,card_univ,hι] using card_le_card t
  apply ((card_le_card sub).trans card_biUnion_le).trans
  rw [sum_congr rfl cardE,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ cardS

theorem majority40_bound (f : Ω → α) (correct : α) :
    let r := ((univ.filter (fun i => f i ≠ correct)).card : ℝ) / Fintype.card Ω
    ((univ.filter (fun x : Fin 40 → Ω => majority40 (f ∘ x) ≠ some correct)).card : ℝ) /
      Fintype.card (Fin 40 → Ω) ≤ 2^40 * r^20 := by
  classical
  let B := univ.filter (fun i => f i ≠ correct)
  let fail := univ.filter (fun x : Fin 40 → Ω => majority40 (f ∘ x) ≠ some correct)
  have count : fail.card ≤ 2^40 * (B.card^20 * (Fintype.card Ω)^20) := by
    apply half_fail_count (k := 20) (Fintype.card_fin 40) f correct fail
    intro x hx
    exact le_of_not_gt (mt (majority40_eq_some_iff (f ∘ x) correct).mpr (mem_filter.mp hx).2)
  have hp : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change (fail.card : ℝ) / Fintype.card (Fin 40 → Ω) ≤
    2^40 * ((B.card:ℝ) / Fintype.card Ω)^20
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg _)).trans
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow,mul_div_assoc]
  rw [show (Fintype.card Ω:ℝ)^40 = (Fintype.card Ω:ℝ)^20 * (Fintype.card Ω:ℝ)^20
      from pow_add _ 20 20,mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')]

end XYSort
end

-- Solutions.PivotProbability
section
namespace XYSort.Cross
open Filter Finset PrefixHash
private theorem root_sixteenth {n p : ℕ} (hn : 65536 ≤ n) (hp : 32 ≤ p) :
    rootCeil n p ^ 16 ≤ n := by
  have ht := (rootCeil_bounds (by omega : 16 ≤ n) (by omega : 8 ≤ p)).2.2.1
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 16).trans hn
  have e : 2 ≤ rootCeil n p - 1 := by omega
  calc
    _ ≤ (2*(rootCeil n p - 1))^16 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^16 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
    _ = (rootCeil n p - 1)^32 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans ht.le

/-- Both classes of retained inputs fit in half the n^(3/4) budget.
Taking integer powers avoids any loss from rounding the sample size. -/
theorem source_fourth : ∀ᶠ n : ℕ in atTop, (sourceLimit n)^4 ≤ n^3 := by
  filter_upwards [eventually_ge_atTop 65536, eventually_polylog (320^8*4^4) 16 (by positivity),
    eventually_polylog (32^4) 4 (by positivity)] with n hn hp hs
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl : Nat.log 2 (4*n) ≤ 2*ell n := (Nat.log_le_clog 2 (4*n)).trans (by omega)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount; omega
  obtain ⟨hr1, _, hr2⟩ := lightR_range (show 0 < n by omega)
  have vol : (2*volumeLimit n)^4 ≤ n^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    unfold volumeLimit
    calc
      _ ≤ ((2*(32*(5*ell n)*ell n*lightR n*(Hpar n)^2))^4)^2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))))) _) _
      _ = (320^8*(ell n)^16)*((lightR n)^2)^4*(Hpar n)^16 := by ring
      _ ≤ (320^8*(ell n)^16)*(4*n)^4*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 _)) (root_sixteenth hn (by decide : 32 ≤ 1000))
      _ = ((320^8*4^4)*(ell n)^16)*n^5 := by ring
      _ ≤ n*n^5 := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  let t := 8*n*Nat.log 2 (4*n) / lightR n
  have big : (2*t)^4 ≤ n^3 := by
    have ht : t*lightR n ≤ 8*n*(2*ell n) :=
      (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ hl)
    have hpos : 0 < lightR n := Nat.succ_pos _
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (lightR n)^4)
    calc
      _ = (2*(t*lightR n))^4 := by ring
      _ ≤ (2*(8*n*(2*ell n)))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _
      _ = (32^4*(ell n)^4)*n^4 := by ring
      _ ≤ n*n^4 := Nat.mul_le_mul_right _ hs
      _ = n^3*n^2 := by ring
      _ ≤ n^3*((lightR n)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr1 _)
      _ = _ := by ring
  change (volumeLimit n + t)^4 ≤ _
  rcases le_total (volumeLimit n) t with h | h
  · exact (Nat.pow_le_pow_left (by omega : volumeLimit n + t ≤ 2*t) _).trans big
  · exact (Nat.pow_le_pow_left (by omega : volumeLimit n + t ≤ 2*volumeLimit n) _).trans vol

private theorem pivot_numeric {n q P : ℕ} (hn : 0 < n) (he : 0 < ell n)
    (hq : q^4 ≤ n^3) (hp : n^3 ≤ (12 * ell n * P)^2)
    (hl : (4*102*12)^4 * (ell n)^8 ≤ n) :
    2^40 * (100*q*ell n + 1 + q)^20 * n^10 ≤ P^20 := by
  let r := max q 1
  have hr : r^4 ≤ n^3 := by
    rcases max_choice q 1 with h|h
    · simpa only [r,h] using hq
    · simpa only [r,h,one_pow] using (Nat.one_le_pow 3 n hn)
  have hb : 100*q*ell n + 1 + q ≤ 102*r*ell n := by
    have h₁ : q ≤ r := le_max_left _ _
    have h₂ : 1 ≤ r := le_max_right _ _
    have h₃ := Nat.le_mul_of_pos_right r he
    have h₄ := Nat.mul_le_mul_right (ell n) h₁
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  have hfour : (4*(100*q*ell n + 1 + q))^4 * n^2 ≤ P^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (12*ell n)^4)
    calc
      _ ≤ (12*ell n)^4 * ((4*(102*r*ell n))^4*n^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) _))
      _ = ((4*102*12)^4 * (ell n)^8) * r^4 * n^2 := by ring
      _ ≤ n * n^3 * n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hr)
      _ = (n^3)^2 := by ring
      _ ≤ ((12*ell n*P)^2)^2 := Nat.pow_le_pow_left hp _
      _ = _ := by ring
  calc
    _ = ((4*(100*q*ell n + 1 + q))^4 * n^2)^5 := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_pow]; rfl
    _ ≤ (P^4)^5 := Nat.pow_le_pow_left hfour _
    _ = _ := by rw [← pow_mul]

/-- With forty independent trials, the contribution from twenty or more
bad pivot trials is at most n⁻¹⁰, uniformly in the retained source count. -/
theorem pivot_probability : ∀ᶠ n : ℕ in atTop, ∀ q ≤ sourceLimit n,
    (2:ℝ)^40 * (((100*q*ell n+1:ℕ):ℝ) / (primes n).card + (q:ℝ) / (n:ℝ)^20)^20 ≤
      1 / (n:ℝ)^10 := by
  filter_upwards [eventually_ge_atTop 2,source_fourth,eventually_prime_list_lower,
    eventually_primes_nonempty,eventually_polylog ((4*102*12)^4) 8 (by positivity)]
    with n hn hs hp hpr hl
  intro q hq
  have hn' : 0 < n := by omega
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have hP := card_pos.mpr hpr
  have hc : (primes n).card ≤ n^20 := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Icc]
    have hsqrt := Nat.sqrt_le_self (n^3)
    have hpow : n^3 ≤ n^20 := Nat.pow_le_pow_right hn' (by decide)
    omega
  have h := pivot_numeric hn' he ((Nat.pow_le_pow_left hq 4).trans hs) hp hl
  have hdiv : (q:ℝ) / (n:ℝ)^20 ≤ (q:ℝ) / (primes n).card :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hc)
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hdiv _) 20) (by positivity))
  rw [← add_div,div_pow,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

end XYSort.Cross
end

-- Solutions.LightLaw
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n M : ℕ} {U : Program}
theorem den_le (hn : 16 ≤ n) : den n ≤ n := by
  obtain ⟨hp,_,_,h4⟩ := rootCeil_bounds (p:=1000) hn (by decide)
  have hs := (lightDen_range hp h4).1
  have pos := den_pos n
  exact (Nat.le_mul_of_pos_right _ pos).trans
    ((show den n * den n ≤ (den n)^2 * (rootCeil n 1000)^4 by
      rw [← sq]; exact Nat.le_mul_of_pos_right _ (by positivity)).trans hs)

theorem den_dvd (U : Program) (hn : 16 ≤ n) : den n ∣ radix U n := by
  have h := (den_le hn).trans (show n ≤ radix U n by
    simpa using (radix_power_lt U n (a:=1) (by omega)).le)
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h)

theorem count_bound (hn : 16 ≤ n) : 0 < count n ∧ count n ≤ 5*(ell n)^2 := by
  have hp : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have ht : roundCount n ≤ 5*ell n := by have := clog_four n; unfold roundCount; omega
  refine ⟨Nat.mul_pos (Nat.succ_pos _) hp,?_⟩
  rw [sq,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ht

theorem fits (hn : 16 ≤ n) (hbudget : 10*(ell n)^2 ≤ n) :
    count n * (2*n) ≤ n^2 := by
  have := (count_bound hn).2
  calc
    _ = (2*count n)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (sq _).symm

theorem slot_inj (hs : count n * (2*n) ≤ n^2) : Function.Injective (slot hs) := by
  rintro ⟨t,j,b,i⟩ ⟨t',j',b',i'⟩ he
  have h := congrArg Fin.val he
  dsimp only [slot,offset] at h
  have same : (stage t j).val = (stage t' j').val := by
    rcases lt_trichotomy (stage t j).val (stage t' j').val with lt|eq|gt
    · have a := Nat.mul_le_mul_right (2*n) (show (stage t j).val+1 ≤ _ from lt)
      rw [Nat.succ_mul] at a
      split_ifs at h <;> omega
    · exact eq
    · have a := Nat.mul_le_mul_right (2*n) (show (stage t' j').val+1 ≤ _ from gt)
      rw [Nat.succ_mul] at a
      split_ifs at h <;> omega
  have eq : (t,j)=(t',j') := finProdFinEquiv.injective (Fin.ext same)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  cases b <;> cases b' <;> simp only [Bool.false_eq_true,if_false,if_true] at h
  all_goals first | omega | rw [show i=i' by ext;omega]

def viewEquiv (n : ℕ) : (Slot n → Fin (den n)) ≃ RoundTape n where
  toFun := view
  invFun x a := if a.2.2.1 then (x a.1 a.2.1).2 a.2.2.2 else (x a.1 a.2.1).1 a.2.2.2
  left_inv x := by funext a; rcases a with ⟨t,j,b,i⟩;cases b <;> rfl
  right_inv _ := rfl

theorem fraction {I A D : Type} [Fintype I] [Fintype A] [Fintype D]
    [DecidableEq A] [Nonempty D] (e : I ≃ D × A) (B : Finset A) :
    ((univ.filter fun i : I => (e i).2 ∈ B).card : ℝ) / Fintype.card I =
      (B.card:ℝ) / Fintype.card A := by
  have eq : (univ.filter fun i : I => (e i).2 ∈ B) = ((univ : Finset D) ×ˢ B).map e.symm.toEmbedding := by
    ext i
    simp only [mem_filter,mem_map_equiv,Equiv.symm_symm,mem_product,mem_univ]
  rw [eq,card_map,card_product,card_univ,Fintype.card_congr e,Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']

end XYSort.RAM.Request
end

-- Solutions.LightRead
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data}
theorem space_of (hn : 32 ≤ n) (hf : 70 ≤ U.factor) (budget : 10*(ell n)^2≤n) :
    Space U n := by
  have mid : 24*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have big : 2*n^3 ≤ n^4 := by rw [pow_succ' n 3];exact Nat.mul_le_mul_right _ (by omega)
  have huge : 2*n^4 ≤ n^5 := by rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ (by omega)
  have rad := radix_power_lt U n (a:=5) (by omega)
  exact ⟨hn,fits (by omega) budget,by rw [sq];exact Nat.le_mul_of_pos_left n (by omega),mid,big,by omega⟩

def Hit (w : Fin (n^2) → Fin (radix U n)) (hs : count n * (2*n) ≤ n^2)
    (p : IndexPair n) (k : Fin (count n)) :=
  (w ⟨_,(offset_lt k false p.1).trans_le hs⟩).val % den n = 0 ∧
  (w ⟨_,(offset_lt k true p.2).trans_le hs⟩).val % den n = 0

theorem hit_iff (w : Fin (n^2) → Fin (radix U n)) (hs : count n * (2*n) ≤ n^2)
    (p : Fin M → IndexPair n) (i : Fin M) :
    (∃ k, Hit (U:=U) w hs (p i) k) ↔ ∃ t, fires p (drawn (U:=U) hs w) t i := by
  constructor
  · rintro ⟨k,hx,hy⟩
    obtain ⟨⟨t,j⟩,rfl⟩ := (@finProdFinEquiv (roundCount n) (ell n)).surjective k
    exact ⟨t,j,Fin.ext hx,Fin.ext hy⟩
  · rintro ⟨t,j,hx,hy⟩
    exact ⟨stage t j,congrArg Fin.val hx,congrArg Fin.val hy⟩

def setup : List Prim :=
  [.const 7 0,.const 8 0,.bin 10 .div 6 0,.bin 11 .rem 6 0,.bin 11 .add 0 11]

def fetch : List Prim :=
  [.bin 12 .mul 7 3,.bin 12 .add 2 12,.bin 13 .add 12 10,.bin 14 .add 12 11,
   .load 13 13,.load 14 14,.bin 13 .rem 13 4,.bin 14 .rem 14 4,.bin 13 .add 13 14]

def scan : Cmd := .seq (straight setup) (rangeLoop 7 5 1 (.seq (straight fetch) mark))

def scanTime (n : ℕ) := 5+((11+3)*count n+2)

def Fixed (n : ℕ) (s : Data) := Base n s ∧ s.reg 2=n^4 ∧ s.reg 3=2*n ∧ s.reg 4=den n ∧
  s.reg 5=count n-1

def Saved (s z : Data) := ∀ r, r<7 ∨ r=9 ∨ 15≤r → z.reg r=s.reg r

theorem Fixed.move (h : Fixed n s) (eq : Saved s z) : Fixed n z :=
  ⟨⟨(eq _ (by decide)).trans h.1.1,(eq _ (by decide)).trans h.1.2.1,(eq _ (by decide)).trans h.1.2.2⟩,
    (eq _ (by decide)).trans h.2.1,(eq _ (by decide)).trans h.2.2.1,(eq _ (by decide)).trans h.2.2.2.1,
    (eq _ (by decide)).trans h.2.2.2.2⟩

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
    (w : Fin (n^2) → Fin (radix U n)) (sp : Space U n)
private theorem fetch_run (p : IndexPair n) (k : Fin (count n))
    (fixed : Fixed n s) (ld : Loaded (U:=U) s w)
    (r7 : s.reg 7=k.val) (r10 : s.reg 10=p.1.val) (r11 : s.reg 11=n+p.2.val) :
    ∃ z, Exec U X Y tape (straight fetch) s 9 z ∧ z.mem=s.mem ∧
      (∀ j, j<12 ∨ 15≤j → z.reg j=s.reg j) ∧
      (z.reg 13=0 ↔ Hit (U:=U) w sp.fit p k) := by
  let i : Fin (n^2) := ⟨_,(offset_lt k false p.1).trans_le sp.fit⟩
  let j : Fin (n^2) := ⟨_,(offset_lt k true p.2).trans_le sp.fit⟩
  have ii : n^4+k.val*(2*n)+p.1.val=n^4+i.val := by simp [i,offset,Nat.add_assoc]
  have jj : n^4+k.val*(2*n)+(n+p.2.val)=n^4+j.val := by simp [j,offset,Nat.add_assoc]
  have ir := i.isLt
  have jr := j.isLt
  have rad := sp.rad
  have small := sp.small
  have big := sp.big
  have mid := sp.mid
  have hd := den_le (n:=n) (by have := sp.hn;omega)
  have x := Nat.mod_lt (w i).val (den_pos n)
  have y := Nat.mod_lt (w j).val (den_pos n)
  have sum : (w i).val%den n+(w j).val%den n < radix U n := by omega
  have mul : k.val*(2*n)<radix U n := by omega
  have add : n^4+k.val*(2*n)<radix U n := by omega
  have addi : n^4+i.val < radix U n := by omega
  have addj : n^4+j.val < radix U n := by omega
  refine ⟨_,straight_exec U X Y fetch tape s,rfl,?_,?_⟩
  · intro r hr
    simp only [fetch,calculate,Prim.eval,Data.write,show r≠12 by omega,show r≠13 by omega,
      show r≠14 by omega,if_false]
  · change _ ↔ (w i).val % den n=0 ∧ (w j).val % den n=0
    simp (config := {decide := true}) only [fetch,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r7,r10,r11,fixed.2.1,fixed.2.2.1,fixed.2.2.2.1,Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt add,ii,jj,
      Nat.mod_eq_of_lt addi,Nat.mod_eq_of_lt addj,ld i,ld j,Nat.mod_eq_of_lt (w i).isLt,
      Nat.mod_eq_of_lt (w j).isLt,Nat.mod_eq_of_lt (show (w i).val%den n<radix U n by omega),
      Nat.mod_eq_of_lt (show (w j).val%den n<radix U n by omega),Nat.mod_eq_of_lt sum]
    omega

private theorem mark_run (r8 : s.reg 8≤1) (r9 : s.reg 9=0) (rad : 1<radix U n) :
    ∃ z, Exec U X Y tape mark s 2 z ∧ z.mem=s.mem ∧ (∀ j, j≠8 → z.reg j=s.reg j) ∧
      z.reg 8≤1 ∧ (z.reg 8≠0 ↔ s.reg 8≠0 ∨ s.reg 13=0) := by
  by_cases h : s.reg 13=0
  · refine ⟨_,.ifTrue (by omega) (.prim (.const 8 1)),rfl,?_,?_⟩
    · intro j ne; simp [Prim.eval,Data.write,ne]
    · simp [Prim.eval,Data.write,h,Nat.mod_eq_of_lt rad]
  · exact ⟨s,.ifFalse (by omega) .skip,rfl,fun _ _ => rfl,r8,by simp [h]⟩

def Seen (p : IndexPair n) (k : ℕ) (z : Data) := z.mem=s.mem ∧ Saved s z ∧
  z.reg 10=p.1.val ∧ z.reg 11=n+p.2.val ∧
  z.reg 8≤1 ∧ (z.reg 8≠0 ↔ ∃ j : Fin (count n), j.val<k ∧ Hit (U:=U) w sp.fit p j)

private theorem setup_run (p : IndexPair n) (fixed : Fixed n s) (r6 : s.reg 6=(indexCell n p).val)
    (sp : Space U n) :
    ∃ z, Exec U X Y tape (straight setup) s 5 z ∧ z.reg 7=0 ∧ Seen U s w sp p 0 z := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  have ix : p.1.val<radix U n := by omega
  have iy : p.2.val<radix U n := by omega
  have xy : n+p.2.val<radix U n := by omega
  refine ⟨_,straight_exec U X Y setup tape s,?_,rfl,?_,?_,?_,?_⟩
  · simp [setup,calculate,Prim.eval,Data.write]
  · intro r hr
    simp only [setup,calculate,Prim.eval,Data.write,show r≠7 by omega,show r≠8 by omega,
      show r≠10 by omega,show r≠11 by omega,if_false]
  · simp [setup,calculate,Prim.eval,Data.write,Op.eval,r6,fixed.1.1,(indexCell_decode p).1,Nat.mod_eq_of_lt ix]
  · simp [setup,calculate,Prim.eval,Data.write,Op.eval,r6,fixed.1.1,(indexCell_decode p).2,
      Nat.mod_eq_of_lt iy,Nat.mod_eq_of_lt xy]
  · simp [setup,calculate,Prim.eval,Data.write]

set_option maxHeartbeats 900000 in
theorem scan_run (p : Fin M → IndexPair n) (i : Fin M) (fixed : Fixed n s)
    (ld : Loaded (U:=U) s w) (r6 : s.reg 6=(indexCell n (p i)).val) :
    ∃ z, Exec U X Y tape scan s (scanTime n) z ∧ z.mem=s.mem ∧ Saved s z ∧
      z.reg 8≤1 ∧ (z.reg 8≠0 ↔ ∃ t, fires p (drawn (U:=U) sp.fit w) t i) := by
  have hn := sp.hn
  have rad := sp.rad
  have small := sp.small
  have cnt := (count_bound (n:=n) (by omega)).1
  have le := (Nat.le_mul_of_pos_right (count n) (show 0<2*n by omega)).trans sp.fit
  obtain ⟨a,ea,start,init⟩ := setup_run U X Y tape s w (p i) fixed r6 sp
  have fixed' := fixed.move init.2.1
  obtain ⟨z,ez,_,_,_,endI⟩ := exec_range U X Y (dropTape tape 5) a (.seq (straight fetch) mark)
      (Seen U s w sp (p i)) 11 (cur:=7) (last:=5) (one:=1) (base:=0) (m:=count n)
      (by decide) (by decide) (by omega) (by omega) start (by simpa using fixed'.2.2.2.2)
      fixed'.1.2.1 init (by
        intro k hk b t rb _ _ inv
        rw [zero_add] at rb
        obtain ⟨mem,sav,x,y,r8,ih⟩ := inv
        have fb := fixed.move sav
        have ld' : Loaded (U:=U) b w := fun j => by rw [mem]; exact ld j
        obtain ⟨d,ed,md,rd,hd⟩ := fetch_run U X Y t b w sp (p i) ⟨k,hk⟩ fb ld' rb x y
        obtain ⟨e,ee,me,re,e8,he⟩ := mark_run U X Y (dropTape t 9) d
          ((rd _ (by decide)).trans_le r8)
          ((rd _ (by decide)).trans fb.1.2.2) (by omega)
        have reg (r : ℕ) (h : r<8 ∨ 9≤r ∧ r<12 ∨ 15≤r) : e.reg r=b.reg r :=
          (re _ (by omega)).trans (rd _ (by omega))
        rw [rd 8 (by decide),ih,hd] at he
        refine ⟨e,.seq ed ee,by simpa using (reg _ (by decide : 7<8 ∨ _)).trans rb,
          by simpa using (reg 5 (by decide)).trans fb.2.2.2.2,
          (reg _ (by decide)).trans fb.1.2.1,me.trans (md.trans mem),?_,
          (reg _ (by decide)).trans x,(reg _ (by decide)).trans y,e8,?_⟩
        · intro j hj
          simp only [Data.write,show j≠7 by omega,if_false]
          exact (reg j (by omega)).trans (sav _ hj)
        · change e.reg 8≠0 ↔ _
          rw [he]
          constructor
          · rintro (⟨j,hj,hit⟩|hit)
            · exact ⟨j,by omega,hit⟩
            · exact ⟨⟨k,hk⟩,Nat.lt_succ_self _,hit⟩
          · rintro ⟨j,hj,hit⟩
            by_cases h : j.val=k
            · right
              rwa [← show j=(⟨k,hk⟩ : Fin (count n)) from Fin.ext h]
            · exact Or.inl ⟨j,by omega,hit⟩)
  obtain ⟨mem,sav,_,_,le,hit⟩ := endI
  refine ⟨z,.seq ea ez,mem,sav,le,?_⟩
  rw [hit,←hit_iff]
  exact exists_congr fun j => and_iff_right j.isLt

end XYSort.RAM.Request
end

-- Solutions.LightRow
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def ptrP (n : ℕ) := n^3+2*n^2

def ptrQ (n : ℕ) := n^3+3*n^2

def Columns (n : ℕ) (s : Data) :=
  Fixed n s ∧ s.reg 15=n^3 ∧ s.reg 16=1+2*n^2 ∧ s.reg 17=1+4*n^2 ∧
    s.reg 18=ptrP n ∧ s.reg 19=ptrQ n

def Maintains (s z : Data) :=
  ∀ j, j<6 ∨ j=9 ∨ 15≤j ∧ j≤20 ∨ 25≤j → z.reg j=s.reg j

theorem Columns.move (h : Columns n s) (eq : Maintains s z) : Columns n z := by
  obtain ⟨⟨⟨r0,r1,r9⟩,r2,r3,r4,r5⟩,r15,r16,r17,r18,r19⟩ := h
  simp only [Columns,Fixed,Base,eq 0 (by decide),eq 1 (by decide),eq 9 (by decide),eq 2 (by decide),
    eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),eq 15 (by decide),eq 16 (by decide),
    eq 17 (by decide),eq 18 (by decide),eq 19 (by decide),r0,r1,r9,r2,r3,r4,r5,r15,r16,r17,r18,r19,and_self]

theorem links_move (h : Gap.Links s tag P Q) (hm : M≤n^2) (hn : 32≤n)
    (mem : ∀ a, a<ptrP n → z.mem a=s.mem a) :
    Gap.Links z tag P Q := by
  have sep : 24*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have pos : 0 < n^2 := by positivity
  have size := sampleLength_le (n:=n) (by omega)
  intro i
  dsimp only
  specialize h i
  dsimp only at h
  unfold ptrP at mem
  rw [mem (n^3+i.val) (by omega),mem (1+2*n^2+_) (by omega),
    mem (1+21*n^2+_) (by omega),mem (1+4*n^2+_) (by omega),mem (1+4*n^2+_) (by omega)]
  exact h

def readOps : List Prim :=
  [.bin 21 .sub 20 1,.bin 23 .add 18 21,.bin 24 .add 19 21,
   .bin 22 .add 15 21,.load 22 22,.bin 6 .add 16 22,.load 6 6,
   .bin 6 .add 17 6,.load 6 6,.bin 22 .add 17 22,.load 22 22]

def switchOps : List Prim := [.store 23 8,.bin 6 .add 22 9]

def row : Cmd :=
  .seq (straight readOps) (.seq scan (.seq (straight switchOps) (.seq scan (.store 24 8))))

def rowTime (n : ℕ) := 11+(scanTime n+(2+(scanTime n+1)))

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
    (w : Fin (n^2) → Fin (radix U n)) (sp : Space U n)
set_option maxHeartbeats 1300000 in
private theorem read_run (sp : Space U n) (hm : M≤n^2) (i : Fin M)
    (col : Columns n s) (links : Gap.Links s tag P Q) (r20 : s.reg 20=1+i.val) :
    ∃ z, Exec U X Y tape (straight readOps) s 11 z ∧ z.mem=s.mem ∧ Maintains s z ∧
      z.reg 6=(indexCell n (P i)).val ∧ z.reg 22=(indexCell n (Q i)).val ∧
      z.reg 23=ptrP n+i.val ∧ z.reg 24=ptrQ n+i.val := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨fixed,r15,r16,r17,r18,r19⟩ := col
  let a := s.mem (n^3+i.val)
  let b := s.mem (1+2*n^2+a)
  have ha : a<n^2 := (links i).1.trans_le (sampleLength_le (by omega))
  have hb : b<n^2 := (links i).2.1.trans_le (sampleLength_le (by omega))
  have eqP : s.mem (1+4*n^2+b)=(indexCell n (P i)).val := (links i).2.2.2.1
  have eqQ : s.mem (1+4*n^2+a)=(indexCell n (Q i)).val := (links i).2.2.2.2
  have sub : (1+i.val+radix U n-1)%radix U n=i.val := by
    rw [show 1+i.val+radix U n-1=i.val+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have fs : n^3+i.val<radix U n := by omega
  have pa : ptrP n+i.val<radix U n := by unfold ptrP;omega
  have qa : ptrQ n+i.val<radix U n := by unfold ptrQ;omega
  have ia : 1+2*n^2+a<radix U n := by omega
  have ja : 1+4*n^2+a<radix U n := by omega
  have jb : 1+4*n^2+b<radix U n := by omega
  have ar : a<radix U n := by omega
  have br : b<radix U n := by omega
  have pi : (indexCell n (P i)).val<radix U n := by omega
  have qi : (indexCell n (Q i)).val<radix U n := by omega
  unfold b a at *
  refine ⟨_,straight_exec U X Y readOps tape s,rfl,?_,?_⟩
  · intro r hr
    simp only [readOps,calculate,Prim.eval,Data.write,show r≠6 by omega,show r≠21 by omega,
      show r≠22 by omega,show r≠23 by omega,show r≠24 by omega,if_false]
  · simp (config := {decide := true}) only [readOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      fixed.1.2.1,r20,r15,r16,r17,r18,r19,sub,Nat.mod_eq_of_lt fs,Nat.mod_eq_of_lt pa,Nat.mod_eq_of_lt qa,
      Nat.mod_eq_of_lt ia,Nat.mod_eq_of_lt ja,Nat.mod_eq_of_lt jb,Nat.mod_eq_of_lt ar,Nat.mod_eq_of_lt br,
      eqP,eqQ,Nat.mod_eq_of_lt pi,Nat.mod_eq_of_lt qi,and_self]

set_option maxHeartbeats 1200000 in
theorem row_run (hm : M≤n^2) (i : Fin M)
    (col : Columns n s) (links : Gap.Links s tag P Q) (r20 : s.reg 20=1+i.val)
    (loaded : Loaded (U:=U) s w) :
    ∃ z, Exec U X Y tape row s (rowTime n) z ∧ Maintains s z ∧
      (∀ a, a≠ptrP n+i.val → a≠ptrQ n+i.val → z.mem a=s.mem a) ∧
      z.mem (ptrP n+i.val)≤1 ∧ z.mem (ptrQ n+i.val)≤1 ∧
      (z.mem (ptrP n+i.val)≠0 ↔ ∃ t, fires P (drawn (U:=U) sp.fit w) t i) ∧
      (z.mem (ptrQ n+i.val)≠0 ↔ ∃ t, fires Q (drawn (U:=U) sp.fit w) t i) := by
  obtain ⟨a,ea,ma,sa,ap,aq,ai,aj⟩ := read_run U X Y tape s sp hm i col links r20
  have fa := (col.move sa).1
  have la : Loaded (U:=U) a w := fun j => by rw [ma]; exact loaded j
  let ta := dropTape tape 11
  obtain ⟨b,eb,mb,sb,pbit,hp⟩ := scan_run U X Y ta a w sp P i fa la ap
  let tb := dropTape ta (scanTime n)
  let c := calculate U X Y tb b switchOps
  have ec : Exec U X Y tb (straight switchOps) b 2 c := straight_exec U X Y switchOps tb b
  have sc (j : ℕ) (hj : j≠6) : c.reg j=b.reg j := by
    simp only [c,calculate,switchOps,Prim.eval,Data.write,Data.store,hj,if_false]
  have mc (j : ℕ) : c.mem j=if j=ptrP n+i.val then b.reg 8 else s.mem j := by
    simp only [c,calculate,switchOps,Prim.eval,Data.write,Data.store,sb 23 (by decide),ai,mb,ma]
  have hn := sp.hn
  have mid := sp.mid
  have big := sp.big
  have rad := sp.rad
  have cq : c.reg 6=(indexCell n (Q i)).val := by
    simp [c,calculate,switchOps,Prim.eval,Data.write,Data.store,Op.eval,sb 22 (by decide),aq,
      sb 9 (by decide),fa.1.2.2,Nat.mod_eq_of_lt (show (indexCell n (Q i)).val<radix U n by omega)]
  have lc : Loaded (U:=U) c w := by
    intro j
    rw [mc,if_neg (by unfold ptrP;omega),loaded]
  have keep : Maintains s c :=
    fun j hj => (sc j (by omega)).trans ((sb j (by omega)).trans (sa j hj))
  obtain ⟨d,ed,md,sd,qbit,hq⟩ := scan_run U X Y (dropTape tb 2) c w sp Q i (col.move keep).1 lc cq
  have dj := (sd 24 (by decide)).trans ((sc _ (by decide)).trans ((sb _ (by decide)).trans aj))
  refine ⟨_,.seq ea (.seq eb (.seq ec (.seq ed (.prim (.store 24 8))))),
    fun j hj => (sd j (by omega)).trans (keep j hj),?_,?_,?_,?_,?_⟩
  · intro j j1 j2
    simp only [Prim.eval,Data.store,dj,j2,if_false,md,mc,j1]
  · simp only [Prim.eval,Data.store,dj,if_neg (show ptrP n+i.val≠ptrQ n+i.val by
      unfold ptrP ptrQ; omega),md,mc,if_true]
    exact pbit
  · simp only [Prim.eval,Data.store,dj,if_true]
    exact qbit
  · simp only [Prim.eval,Data.store,dj,if_neg (show ptrP n+i.val≠ptrQ n+i.val by
      unfold ptrP ptrQ; omega),md,mc,if_true]
    exact hp
  · simp only [Prim.eval,Data.store,dj,if_true]
    exact hq

end XYSort.RAM.Request
end

-- Solutions.LightSweep
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 25≤j → z.reg j=s.reg j

theorem Kept.trans {a : Data} (h : Kept s a) (g : Kept a z) : Kept s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Kept.base (h : Kept s z) (b : Base n s) : Base n z :=
  ⟨(h _ (by decide)).trans b.1,(h _ (by decide)).trans b.2.1,(h _ (by decide)).trans b.2.2⟩

def Flags (z : Data) (P Q : Fin M → IndexPair n) (T : RoundTape n) (i : Fin M) :=
  z.mem (ptrP n+i.val)≤1 ∧ z.mem (ptrQ n+i.val)≤1 ∧
  (z.mem (ptrP n+i.val)≠0 ↔ ∃ t, fires P T t i) ∧
  (z.mem (ptrQ n+i.val)≠0 ↔ ∃ t, fires Q T t i)

def sweep : Cmd := rangeLoop 20 34 1 row

def sweepTime (n M : ℕ) := (rowTime n+3)*M+2

theorem sweep_bound (hn : 32≤n) (hm : M≤sampleLength n) : sweepTime n M ≤ 400*n^2 := by
  have size := hm.trans (sampleLength_le (by omega))
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have den : 0<sampleDenom n := by unfold sampleDenom Lpar; positivity
  have cap := (Nat.le_div_iff_mul_le den).mp hm
  have hd : (ell n)^2 ≤ sampleDenom n := by
    unfold sampleDenom Lpar
    simpa using Nat.pow_le_pow_right (show 0<(ell n)^2 by positivity) (by decide : 1≤4)
  have many : count n * M ≤ 5*(n^2+1) := calc
    _ ≤ 5*sampleDenom n*M := Nat.mul_le_mul_right _ ((count_bound (by omega)).2.trans
      (Nat.mul_le_mul_left _ hd))
    _ = 5*(M*sampleDenom n) := by ring
    _ ≤ 5*(n^2+1) := Nat.mul_le_mul_left _ cap
  have eq : sweepTime n M = 28*(count n*M)+31*M+2 := by
    unfold sweepTime rowTime scanTime; ring
  have low : 32^2 ≤ n^2 := Nat.pow_le_pow_left hn _
  omega

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
    (w : Fin (n^2) → Fin (radix U n)) (sp : Space U n)
set_option maxHeartbeats 1200000 in
theorem sweep_run (hm : M≤n^2)
    (col : Columns n s) (links : Gap.Links s tag P Q) (r20 : s.reg 20=1)
    (r34 : s.reg 34=M) (loaded : Loaded (U:=U) s w) :
    ∃ z, Exec U X Y tape sweep s (sweepTime n M) z ∧ Kept s z ∧
      Frame s z (ptrP n) (2*n^2) ∧ ∀ i, Flags z P Q (drawn (U:=U) sp.fit w) i := by
  have hn := sp.hn
  have mid := sp.mid
  have big := sp.big
  have rad := sp.rad
  have small := sp.small
  let I (k : ℕ) (d : Data) := Kept s d ∧ Columns n d ∧ Frame s d (ptrP n) (2*n^2) ∧
    ∀ i : Fin M, i.val<k → Flags d P Q (drawn (U:=U) sp.fit w) i
  have init : I 0 s := ⟨fun _ _ => rfl,col,fun _ _ => rfl,fun _ h => False.elim (by omega)⟩
  obtain ⟨z,e,_,_,_,keep,_,fr,all⟩ := exec_range U X Y tape s row I (rowTime n)
      (cur:=20) (last:=34) (one:=1) (base:=1) (m:=M)
      (by decide) (by decide) (by omega) (by omega) r20 (by omega) col.1.1.2.1 init (by
        intro k hk b t rb _ _ inv
        obtain ⟨keep,cols,fr,done⟩ := inv
        have lb : Loaded (U:=U) b w := fun j =>
          (fr _ (by unfold ptrP; omega)).trans (loaded j)
        have links' := links_move (z:=b) links hm hn (fun j hj => fr j (Or.inl hj))
        obtain ⟨d,ed,rd,md,pbit,qbit,hp,hq⟩ := row_run U X Y t b w sp hm ⟨k,hk⟩ cols links' rb lb
        dsimp only at md hp hq
        let c := d.write (radix U n) 20 (1+k+1)
        have stay (j : ℕ) (hj : j<6 ∨ j=9 ∨ 15≤j ∧ j<20 ∨ 25≤j) : c.reg j=b.reg j := by
          simp only [c,Data.write,show j≠20 by omega,if_false]
          exact rd j (by omega)
        have eq (j : ℕ) (hj : j<2 ∨ j=9 ∨ 25≤j) : d.reg j=s.reg j :=
          (rd j (by omega)).trans (keep j hj)
        have dcol := cols.move rd
        refine ⟨d,ed,(rd _ (by decide)).trans rb,by rw [eq 34 (by decide),r34];omega,
          dcol.1.1.2.1,keep.trans (fun j hj => stay _ (by omega)),?_,?_,?_⟩
        · exact dcol
        · intro j hj
          unfold ptrP at hj
          exact (md j (by unfold ptrP;omega) (by unfold ptrQ;omega)).trans (fr _ hj)
        · intro i hi
          by_cases h : i.val=k
          · obtain rfl : i=⟨k,hk⟩ := Fin.ext h
            exact ⟨pbit,qbit,hp,hq⟩
          · change Flags d P Q _ i
            unfold Flags
            rw [md (ptrP n+i.val) (by omega) (by unfold ptrP ptrQ;omega),
              md (ptrQ n+i.val) (by unfold ptrP ptrQ;omega) (by omega)]
            exact done _ (by omega))
  exact ⟨z,e,keep,fr,fun i => all _ i.isLt⟩

end XYSort.RAM.Request
end

-- Solutions.LightRootRAM
section
namespace XYSort.RAM.Request
open MS
set_option exponentiation.threshold 1100
variable {n : ℕ} {U : Program} {s z : Data}
theorem hpar_le (hn : 32≤n) : Hpar n ≤ n := by
  obtain ⟨p,_,_,h⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  exact (show rootCeil n 1000 ≤ _ by simpa using Nat.pow_le_pow_right p (by decide : 1≤4)).trans h

theorem hpar_fits (sp : Space U n) (hn : 2^1000≤n) : (Hpar n)^1000 < radix U n := by
  have p := sp.hn
  obtain ⟨pos,_,low,_⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change (Hpar n-1)^1000<n at low
  have two : 2 ≤ Hpar n := by
    by_contra! h
    have large := (rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)).2.1
    change n ≤ (Hpar n)^1000 at large
    have a := large.trans (Nat.pow_le_pow_left (show Hpar n≤1 by omega) 1000)
    rw [one_pow] at a
    omega
  have rad := sp.rad
  calc
    _ ≤ (2*(Hpar n-1))^1000 := Nat.pow_le_pow_left (by omega) _
    _ = 2^1000*(Hpar n-1)^1000 := mul_pow _ _ _
    _ ≤ n*n := Nat.mul_le_mul hn low.le
    _ < radix U n := by rw [←sq];omega

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
theorem iterate (x y : ℕ) (body : Cmd) (c m : ℕ) (I : ℕ → Data → Prop) (init : I 0 s)
    (stop : ∀ z, I m z → ¬z.reg x≤z.reg y)
    (step : ∀ k<m, ∀ a, I k a → a.reg x≤a.reg y ∧ ∀ t, ∃ b,
      Exec U X Y t body a c b ∧ I (k+1) b) :
    ∃ z, Exec U X Y tape (.whileLE x y body) s ((1+c+1)*m+2) z ∧ I m z := by
  have loop (r i : ℕ) (e : i+r=m) (d : Data) (w : ℕ → Fin (radix U n)) (hd : I i d) :
      ∃ z, Exec U X Y w (.whileLE x y body) d ((1+c+1)*r+2) z ∧ I m z := by
    induction r generalizing i d w with
    | zero =>
      rw [Nat.add_zero] at e
      subst i
      exact ⟨d,.whileFalse (stop _ hd),hd⟩
    | succ r ih =>
      obtain ⟨go,run⟩ := step i (by omega) d hd
      obtain ⟨a,ea,ha⟩ := run (dropTape w 1)
      obtain ⟨b,eb,hb⟩ := ih (i+1) (by omega) a (dropTape w (1+c+1)) ha
      rw [Nat.mul_succ,show (1+c+1)*r+(1+c+1)+2=1+c+1+((1+c+1)*r+2) by omega]
      exact ⟨b,.whileTrue go ea eb,hb⟩
  exact loop m 0 (by omega) s tape init

def rootTime (n : ℕ) := 4+((1+4005+1)*Hpar n+2)

private theorem pow_run (i : ℕ) (r6 : s.reg 6=i) (r11 : s.reg 11=1000) (one : s.reg 1=1)
    (fit : (i+1)^1000 < radix U n) (room : 1001 < radix U n) :
    ∃ z, Exec U X Y tape power s 4005 z ∧ Kept s z ∧ z.mem=s.mem ∧
      z.reg 6=i+1 ∧ z.reg 7=(i+1)^1000 ∧ z.reg 8=s.reg 8 ∧ z.reg 11=1000 := by
  have ir : i+1 < radix U n :=
    lt_of_le_of_lt (by simpa using Nat.pow_le_pow_right (Nat.succ_pos i) (by decide : 1≤1000)) fit
  let a := calculate U X Y tape s powStart
  have ar (j : ℕ) (hj : j≠6 ∧ j≠7 ∧ j≠10) : a.reg j=s.reg j := by
    simp only [a,powStart,calculate,Prim.eval,Data.write,hj.1,hj.2.1,hj.2.2,if_false]
  have a6 : a.reg 6=i+1 := by
    simp [a,powStart,calculate,Prim.eval,Data.write,Op.eval,one,r6,Nat.mod_eq_of_lt ir]
  let I (k : ℕ) (b : Data) := Kept s b ∧ b.mem=s.mem ∧ b.reg 6=i+1 ∧
    b.reg 7=(i+1)^k ∧ b.reg 8=s.reg 8
  have init : I 0 a := ⟨fun j hj => ar _ (by omega),rfl,a6,Nat.mod_eq_of_lt (by omega),ar _ (by decide)⟩
  obtain ⟨z,ez,_,l,_,k,m,x,y,h⟩ :=
    exec_range U X Y (dropTape tape 3) a (.bin 7 .mul 7 6) I 1 (cur:=10) (last:=11) (one:=1)
      (base:=1) (m:=1000) (by decide) (by decide) (by decide) room
      (Nat.mod_eq_of_lt (by omega)) ((ar _ (by decide)).trans r11) ((ar _ (by decide)).trans one)
      init (by
        intro j hj b t r10 last unit inv
        obtain ⟨keep,mem,b6,b7,b8⟩ := inv
        refine ⟨_,.prim _,r10,last,unit,?_,mem,b6,?_,b8⟩
        · intro r hr
          simp only [Prim.eval,Data.write,show r≠7 by omega,show r≠10 by omega,if_false]
          exact keep _ hr
        · change (b.reg 7*b.reg 6)%radix U n=(i+1)^(j+1)
          rw [b7,b6,←Nat.pow_succ,Nat.mod_eq_of_lt
            ((Nat.pow_le_pow_right (Nat.succ_pos i) (show j+1≤1000 from hj)).trans_lt fit)])
  exact ⟨z,.seq (straight_exec U X Y powStart tape s) ez,k,m,x,y,h,l⟩

set_option maxHeartbeats 800000 in
theorem root_run (sp : Space U n) (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec U X Y tape root s (rootTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 6=Hpar n := by
  have hn' := sp.hn
  have rad := sp.rad
  have small := sp.small
  have huge := Nat.pow_le_pow_left hn' 2
  have room : 1001<radix U n := by omega
  have fit := hpar_fits sp hn
  obtain ⟨_,high,low,_⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change n ≤ (Hpar n)^1000 at high
  change (Hpar n-1)^1000 < n at low
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 6=i ∧
    a.reg 7=i^1000 ∧ a.reg 8=n-1 ∧ a.reg 11=1000
  let a := calculate U X Y tape s rootInit
  have sub : (n+radix U n-1)%radix U n=n-1 := by
    rw [show n+radix U n-1=n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,?_,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,rootInit,calculate,Prim.eval,Data.write,show j≠6 by omega,show j≠7 by omega,
        show j≠8 by omega,show j≠11 by omega,if_false]
    all_goals simp [a,rootInit,calculate,Prim.eval,Data.write,Op.eval,base.1,base.2.1,sub]
  obtain ⟨z,ez,st,mem,hz,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 8 power 4005 (Hpar n) I init (by
      rintro d ⟨_,_,_,r7,r8,_⟩
      omega) (by
      rintro i hi d ⟨keep,mem,r6,r7,r8,r11⟩
      have lt := (Nat.pow_le_pow_left (show i≤Hpar n-1 by omega) 1000).trans_lt low
      refine ⟨by omega,?_⟩
      intro t
      obtain ⟨e,ee,ke,me,e6,e7,e8,e11⟩ :=
        pow_run U X Y t d i r6 r11 ((keep _ (by decide)).trans base.2.1)
          ((Nat.pow_le_pow_left (show i+1≤Hpar n from hi) 1000).trans_lt fit) room
      exact ⟨e,ee,keep.trans ke,me.trans mem,e6,e7,e8.trans r8,e11⟩)
  exact ⟨z,.seq (straight_exec U X Y rootInit tape s) ez,st,mem,hz⟩

end XYSort.RAM.Request
end

-- Solutions.LightScale
section
namespace XYSort.RAM.Request
open MS
variable {n : ℕ} {U : Program} {s z : Data}
def quotient (n : ℕ) := n/(Hpar n)^4

def level (n : ℕ) := Nat.log 4 (quotient n)

def denTime (n : ℕ) := 6+(4*level n+2)

def logTime (n : ℕ) := 4+(4*ell n+2)

theorem level_le (n : ℕ) : level n ≤ n :=
  (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)

theorem four_clog (hn : 32≤n) : Nat.clog 2 (4*n) = ell n + 1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have lt : 2^(ell n-1) < 2*n := Nat.pow_lt_of_lt_clog (show ell n-1<ell n by omega)
  have step : 2^ell n < 4*n := by
    rw [← show ell n-1+1=ell n from Nat.sub_add_cancel p, pow_succ]
    omega
  exact le_antisymm (clog_four _) ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr step)

theorem ell_space (hn : 32≤n) : 2^ell n < 4*n ∧ ell n ≤ 4*n := by
  have lt : 2^ell n < 4*n := Nat.pow_lt_of_lt_clog (by rw [four_clog hn];omega)
  exact ⟨lt,(Nat.lt_two_pow_self.trans lt).le⟩

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 850000 in
theorem den_run (sp : Space U n) (base : Base n s) (r6 : s.reg 6=Hpar n) :
    ∃ z, Exec U X Y tape denCmd s (denTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 4=den n := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨hpos,_,_,h4⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change (Hpar n)^4≤n at h4
  change 0<Hpar n at hpos
  have q : 0<quotient n := Nat.div_pos h4 (by positivity)
  have bound : quotient n ≤ n := Nat.div_le_self _ _
  have h2 : (Hpar n)^2 ≤ n := (Nat.pow_le_pow_right hpos (by decide : 2≤4)).trans h4
  have d : 2^level n ≤ n := den_le (by omega)
  have p : 4^level n ≤ n := (Nat.pow_log_le_self _ q.ne').trans bound
  have q' : quotient n < 4^(level n+1) := Nat.lt_pow_succ_log_self (by decide) _
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 4=2^i ∧
    a.reg 6=quotient n ∧ a.reg 7=4^(i+1) ∧ a.reg 8=4
  let a := calculate U X Y tape s denInit
  have init : I 0 a := by
    refine ⟨?_,rfl,Nat.mod_eq_of_lt (by omega),?_,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,denInit,calculate,Prim.eval,Data.write,show j≠4 by omega,show j≠6 by omega,
        show j≠7 by omega,show j≠8 by omega,if_false]
    · have e : (Hpar n)^2*(Hpar n)^2=(Hpar n)^4 := by ring
      have sq' := (sq (Hpar n)).symm
      have mc : quotient n < radix U n := by omega
      unfold quotient at mc
      simp (config := {decide := true}) only [a,denInit,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
        r6,base.1,sq',e,Nat.mod_eq_of_lt (show (Hpar n)^2<radix U n by omega),
        Nat.mod_eq_of_lt (show (Hpar n)^4<radix U n by omega),Nat.mod_eq_of_lt mc,quotient]
  obtain ⟨z,ez,st,mem,hz,_⟩ :=
    iterate U X Y (dropTape tape 6) a 7 6 (straight denBody) 2 (level n) I init (by
      rintro b ⟨_,_,_,b6,b7,_⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b4,b6,b7,b8⟩
      have inc : i+1≤level n := hi
      have l2 := (Nat.pow_le_pow_right (by decide : 0<2) inc).trans d
      have l4 := (Nat.pow_le_pow_right (by decide : 0<4) inc).trans (Nat.pow_log_le_self 4 q.ne')
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y denBody t b,?_,mem,?_,b6,?_,b8⟩
      · intro r hr
        simp only [denBody,calculate,Prim.eval,Data.write,show r≠4 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 4+b.reg 4)%radix U n=_
        rw [b4,←Nat.mul_two,←Nat.pow_succ,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7*b.reg 8)%radix U n=_
        rw [b7,b8,Nat.mod_eq_of_lt (by omega),←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y denInit tape s) ez,st,mem,hz⟩

set_option maxHeartbeats 850000 in
theorem log_run (sp : Space U n) (base : Base n s) (r4 : s.reg 4=den n) :
    ∃ z, Exec U X Y tape logCmd s (logTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧
      z.reg 3=2*n ∧ z.reg 4=den n ∧ z.reg 5=ell n := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨pow,le⟩ := ell_space hn
  have final : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 3=2*n ∧ a.reg 4=den n ∧
    a.reg 5=i ∧ a.reg 6=2*n-1 ∧ a.reg 7=2^i
  let a := calculate U X Y tape s logInit
  have sub : (2*n+radix U n-1)%radix U n=2*n-1 := by
    rw [show 2*n+radix U n-1=2*n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,r4,Nat.zero_mod _,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,logInit,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,if_false]
    all_goals simp (config := {decide := true}) only [a,logInit,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,base.1,base.2.1,←two_mul,Nat.mod_eq_of_lt (show 2*n<radix U n by omega),sub]
  obtain ⟨z,ez,st,mem,h3,h4,h5,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 6 (straight logBody) 2 (ell n) I init (by
      rintro b ⟨_,_,_,_,_,b6,b7⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b3,b4,b5,b6,b7⟩
      have lt : 2^i < 2*n := Nat.pow_lt_of_lt_clog hi
      have b1 := (keep 1 (by decide)).trans base.2.1
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y logBody t b,?_,mem,b3,b4,?_,b6,?_⟩
      · intro r hr
        simp only [logBody,calculate,Prim.eval,Data.write,show r≠5 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 5+b.reg 1)%radix U n=_
        rw [b5,b1,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7+b.reg 7)%radix U n=_
        rw [b7,Nat.mod_eq_of_lt (by omega),←Nat.mul_two,←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y logInit tape s) ez,st,mem,h3,h4,h5⟩

end XYSort.RAM.Request
end

-- Solutions.BatchRank
section
namespace XYSort.RAM.Gap.Batch
open Finset
variable {M n q r : ℕ}
theorem side_lt (b c : Bool) : side b c < 4 := by cases b <;> cases c <;> decide

theorem stamp_lt (e : Event M) : stamp e < 4*M := by
  unfold stamp; have := side_lt e.2.1 e.2.2; omega

theorem stamp_le {e f : Event M} (h : stamp e ≤ stamp f) : e.1 ≤ f.1 := by
  unfold stamp at h; have := side_lt f.2.1 f.2.2
  exact Fin.le_def.mpr (by omega)

theorem side_eq {x y : Bool × Bool} (h : side x.1 x.2 = side y.1 y.2) : x=y := by
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;> first | rfl | contradiction

theorem stamp_inj : Function.Injective (stamp (M:=M)) := by
  intro e f h
  have d := le_antisymm (stamp_le h.le) (stamp_le h.ge)
  apply Prod.ext d
  unfold stamp at h
  rw [d] at h
  exact side_eq (Nat.add_left_cancel h)

theorem total_zero (S : Finset (Event M)) : total S 0 = 0 := by simp [total,prefixSet]

theorem total_mono (S : Finset (Event M)) : Monotone (total S) := by
  intro t u h
  apply card_le_card
  intro e he; exact mem_filter.mpr ⟨(mem_filter.mp he).1,lt_of_lt_of_le (mem_filter.mp he).2 h⟩

theorem total_next (S : Finset (Event M)) (e : Event M) :
    total S (stamp e+1) = total S (stamp e) + if e ∈ S then 1 else 0 := by
  by_cases he : e ∈ S
  · have h : prefixSet S (stamp e+1) = insert e (prefixSet S (stamp e)) := by
      ext f
      simp only [prefixSet,mem_insert,mem_filter]
      constructor
      · rintro ⟨hf,hl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h'|h'
        · exact Or.inr ⟨hf,h'⟩
        · exact Or.inl (stamp_inj h')
      · rintro (rfl|⟨hf,hl⟩)
        · exact ⟨he,by omega⟩
        · exact ⟨hf,by omega⟩
    unfold total
    rw [h,card_insert_of_notMem (by simp [prefixSet]),if_pos he]
  · have h : prefixSet S (stamp e+1) = prefixSet S (stamp e) := by
      ext f
      simp only [prefixSet,mem_filter]
      by_cases hf : f ∈ S
      · have hne : stamp f ≠ stamp e := fun d => he (stamp_inj d ▸ hf)
        exact and_congr_right fun _ => by omega
      · simp [hf]
    unfold total
    rw [h,if_neg he,add_zero]

theorem total_strict {S : Finset (Event M)} {e : Event M} {t : ℕ}
    (he : e ∈ S) (ht : stamp e < t) : total S (stamp e) < total S t := by
  have h := total_mono S (show stamp e+1 ≤ t from ht)
  rw [total_next,if_pos he] at h
  exact h

theorem total_unique {S : Finset (Event M)} {e f : Event M} (he : e ∈ S) (hf : f ∈ S)
    (h : total S (stamp e) = total S (stamp f)) : e=f := by
  rcases lt_trichotomy (stamp e) (stamp f) with d|d|d
  · exact (ne_of_lt (total_strict he d) h).elim
  · exact stamp_inj d
  · exact (ne_of_lt (total_strict hf d) h.symm).elim

theorem select {S : Finset (Event M)} {t i : ℕ} (h : i < total S t) :
    ∃ e ∈ S, stamp e < t ∧ total S (stamp e) = i := by
  induction t with
  | zero => rw [total_zero] at h; omega
  | succ t ih =>
    by_cases h' : i < total S t
    · obtain ⟨e,he,d,v⟩ := ih h'
      exact ⟨e,he,by omega,v⟩
    have he : ∃ e ∈ S, stamp e = t := by
      by_contra hn
      have sub : prefixSet S (t+1) ⊆ prefixSet S t := by
        intro f hf
        obtain ⟨fS,lt⟩ := mem_filter.mp hf
        have : stamp f ≠ t := fun h => hn ⟨f,fS,h⟩
        exact mem_filter.mpr ⟨fS,by omega⟩
      exact h' (lt_of_lt_of_le h (card_le_card sub))
    obtain ⟨e,he,rfl⟩ := he
    rw [total_next,if_pos he] at h
    exact ⟨e,he,by omega,by omega⟩

theorem full_card : Fintype.card (Event M) = 4*M := by
  simp [Event]; ring

theorem total_le (S : Finset (Event M)) (t : ℕ) : total S t ≤ 4*M :=
  (card_le_univ _).trans_eq full_card

variable (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
theorem pack_lt {a u x : ℕ} (ha : a<u) (hx : x<n) : a*n+x < u*n := by
  have h := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at h
  omega

theorem key_lt (hq : q ≤ n) (e : Event M) : key tag P Q e < 4*n^3 := by
  rw [show 4*n^3=4*n*n*n by ring]
  exact pack_lt (pack_lt (pack_lt (side_lt _ _) ((tag e.1).isLt.trans_le hq))
    (pairCoord _ _).isLt) (pairCoord _ _).isLt

theorem unpack {a u x y : ℕ} (hx : x<n) (hy : y<n) (h : a*n+x=u*n+y) :
    a=u ∧ x=y := by
  rcases lt_trichotomy a u with d|d|d
  · have := pack_lt d hx; omega
  · subst a; exact ⟨rfl,Nat.add_left_cancel h⟩
  · have := pack_lt d hy; omega

variable {tag P Q}
theorem key_eq (hq : q ≤ n) {e f : Event M} (h : key tag P Q e = key tag P Q f) :
    e.2 = f.2 ∧ tag e.1 = tag f.1 ∧
    pairCoord e.2.1 (P e.1) = pairCoord f.2.1 (P f.1) ∧
    pairCoord e.2.2 (Q e.1) = pairCoord f.2.2 (Q f.1) := by
  obtain ⟨h,y⟩ := unpack (n:=n) (pairCoord _ _).isLt (pairCoord _ _).isLt h
  obtain ⟨h,x⟩ := unpack (n:=n) (pairCoord _ _).isLt (pairCoord _ _).isLt h
  obtain ⟨h,a⟩ := unpack ((tag e.1).isLt.trans_le hq) ((tag f.1).isLt.trans_le hq) h
  exact ⟨side_eq h,Fin.ext a,Fin.ext x,Fin.ext y⟩

@[simp] theorem mem_bucket {k : Event M → ℕ} {a : ℕ} {e : Event M} :
    e ∈ bucket k a ↔ k e=a := by simp [bucket]

@[simp] theorem mem_hits {k : Event M → ℕ} {r : ℕ} {e : Event M} :
    e ∈ hits k r ↔ pos k e + 1 = r := by simp [hits]

theorem bucket_le (hq : q ≤ n) (a t : ℕ) : total (bucket (key tag P Q) a) t ≤ M := by
  let S := prefixSet (bucket (key tag P Q) a) t
  have inj : Set.InjOn Prod.fst (↑S : Set (Event M)) := by
    intro e he f hf d
    exact Prod.ext d (key_eq hq ((mem_bucket.mp (mem_filter.mp he).1).trans
      (mem_bucket.mp (mem_filter.mp hf).1).symm)).1
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem pos_lt (hq : q ≤ n) (e : Event M) : pos (key tag P Q) e < M := by
  apply lt_of_lt_of_le _ (bucket_le (tag:=tag) (P:=P) (Q:=Q) hq (key tag P Q e) (4*M))
  exact total_strict (mem_bucket.mpr rfl) (stamp_lt e)

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchData
section
namespace XYSort.RAM.Gap.Batch
open Finset Cross
variable {M n q r t K : ℕ} {z : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
def Stored (n : ℕ) (z : Data) (k : Event M → ℕ) (r t : ℕ) : Prop :=
  z.reg 35 = num k r t ∧
  (∀ a, a < 4*n^3 → z.mem (2*n^4+a) = total (bucket k a) t) ∧
  (∀ e, stamp e < t → z.mem (4*n^4+k e*n^2+pos k e)=e.1.val) ∧
  (∀ i, Mark k r t i (z.mem (3*n^4+8*n^2+i.val))) ∧
  ∀ e, stamp e < t → e ∈ hits k r →
    z.mem (3*n^4+num k r (stamp e)) = k e ∧
    z.mem (3*n^4+4*n^2+num k r (stamp e)) = e.1.val ∧
    z.mem (2*n^4+4*n^3+k e) = num k r (stamp e)+1

theorem num_lt (k : Event M → ℕ) (r : ℕ) (e : Event M) :
    num k r (stamp e) < 4*M := by
  have hu := total_strict (mem_univ e) (stamp_lt e)
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hu (total_le _ _))
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩

theorem same_hits {k : Event M → ℕ} {e f : Event M} (he : e ∈ hits k r) (hf : f ∈ hits k r)
    (eq : k e = k f) : e=f := by
  have v : pos k e = pos k f := Nat.add_right_cancel ((mem_hits.mp he).trans (mem_hits.mp hf).symm)
  unfold pos at v
  rw [eq] at v
  exact total_unique (mem_bucket.mpr eq) (mem_bucket.mpr rfl) v

theorem volume (k : Event M → ℕ) (r : ℕ) : num k r (4*M) * r ≤ 4*M := by
  let S := prefixSet (hits k r) (4*M)
  apply le_trans _ (show (univ : Finset (Event M)).card ≤ 4*M by rw [card_univ,full_card])
  calc
    num k r (4*M) * r = ∑ _e ∈ S, r := by simp [S,num,total]
    _ ≤ ∑ e ∈ S, (bucket k (k e)).card := by
      apply sum_le_sum
      intro e he
      have h := mem_hits.mp (mem_filter.mp he).1
      rw [←h]
      exact (total_strict (mem_bucket.mpr rfl) (stamp_lt e)).trans_le (card_filter_le _ _)
    _ = (S.biUnion fun e => bucket k (k e)).card := by
      symm; apply card_biUnion
      intro e he f hf ne
      exact disjoint_left.mpr fun _ x y => ne (same_hits (mem_filter.mp he).1
        (mem_filter.mp hf).1 ((mem_bucket.mp x).symm.trans (mem_bucket.mp y)))
    _ ≤ _ := card_le_univ _ |>.trans_eq card_univ.symm

variable [NeZero r]
omit [NeZero r] in
theorem light_iff (hq : q ≤ n) (i : Fin M) :
    LightAt tag P Q r i ↔ ∀ b c, pos (key tag P Q) (i,b,c)+1 < r := by
  unfold LightAt
  apply forall_congr'
  intro b
  apply forall_congr'
  intro c
  let k := key tag P Q
  let e : Event M := (i,b,c)
  have nxt := total_next (bucket k (k e)) e
  rw [if_pos (mem_bucket.mpr rfl)] at nxt
  change _ ↔ total (bucket k (k e)) (stamp e) + 1 < r
  rw [←nxt]
  apply iff_of_eq
  congr 1
  apply card_bij (fun j _ => (j,b,c))
  · intro j hj
    obtain ⟨hle,ht,hp,hq⟩ := (mem_filter.mp hj).2
    apply mem_filter.mpr
    refine ⟨mem_bucket.mpr ?_,?_⟩
    · simp only [k,e,key,ht,hp,hq]
    · simp only [e,stamp]
      have := Fin.le_def.mp hle; omega
  · intro x _ y _ d; exact congrArg Prod.fst d
  · rintro ⟨j,u⟩ hj
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hj
    obtain ⟨a,d,x,y⟩ := key_eq hq (mem_bucket.mp hmem)
    change u=(b,c) at a
    subst u
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,stamp_le (Nat.le_of_lt_succ hlt),d,x,y⟩,rfl⟩

theorem find_hit {k : Event M → ℕ} (e : Event M) (h : r ≤ pos k e + 1) :
    ∃ f ∈ hits k r, stamp f ≤ stamp e ∧ k f = k e := by
  have nxt := total_next (bucket k (k e)) e
  rw [if_pos (mem_bucket.mpr rfl)] at nxt
  change total _ _ = pos k e + 1 at nxt
  obtain ⟨f,fk,fl,fr⟩ := select (show r-1 < total (bucket k (k e)) (stamp e+1)
    by have := NeZero.pos r; omega)
  have d := mem_bucket.mp fk
  refine ⟨f,mem_hits.mpr ?_,Nat.le_of_lt_succ fl,d⟩
  unfold pos; rw [d,fr]; have := NeZero.pos r; omega

set_option maxHeartbeats 800000 in
theorem read_batches (hq : q ≤ n) (data : Stored n z (key tag P Q) r (4*M)) :
    ∃ K, ∃ B : Batches tag P Q r K, Out z B := by
  let k := key tag P Q
  let N := num k r (4*M)
  have entry (j : Fin N) : ∃ e ∈ hits k r, stamp e < 4*M ∧ num k r (stamp e) = j.val :=
    select j.isLt
  choose E hit early idx using entry
  have occ (j : Fin N) (i : Fin r) :
      ∃ f : Event M, k f=k (E j) ∧ stamp f ≤ stamp (E j) ∧ pos k f=i.val := by
    have nxt := total_next (bucket k (k (E j))) (E j)
    rw [if_pos (mem_bucket.mpr rfl)] at nxt
    have size := nxt.trans (mem_hits.mp (hit j))
    obtain ⟨f,hf,hl,hr⟩ := select (i.isLt.trans_eq size.symm)
    have eq := mem_bucket.mp hf
    refine ⟨f,eq,Nat.le_of_lt_succ hl,?_⟩
    unfold pos; rw [eq]; exact hr
  choose F same prev rank using occ
  let times := fun j => (E j).1
  let b := fun j => (E j).2.1
  let c := fun j => (E j).2.2
  let rows := fun j i => (F j i).1
  have sideF (j i) := (key_eq hq (same j i)).1
  have ids (j) : k (rows j 0,b j,c j)=k (E j) := by
    change k ((F j 0).1,(E j).2)=_
    rw [←sideF j 0]; exact same j 0
  have pick (i : Fin M) (a d : Bool) (hi : r ≤ pos k (i,a,d)+1) :
      ∃ j : Fin N, a=b j ∧ d=c j ∧ times j ≤ i ∧ tag i=tag (rows j 0) ∧
      pairCoord (b j) (P i)=pairCoord (b j) (P (rows j 0)) ∧
      pairCoord (c j) (Q i)=pairCoord (c j) (Q (rows j 0)) := by
    obtain ⟨f,hf,hlt,eq⟩ := find_hit (i,a,d) hi
    let j : Fin N := ⟨num k r (stamp f),total_strict hf (stamp_lt f)⟩
    have ej : E j=f := total_unique (hit j) hf (idx j)
    have id : k (i,a,d)=k (rows j 0,b j,c j) := by rw [ids,ej,eq]
    obtain ⟨u,v,x,y⟩ := key_eq hq id
    change (a,d)=(b j,c j) at u
    cases u
    exact ⟨j,rfl,rfl,by unfold times; rw [ej]; exact stamp_le hlt,v,x,y⟩
  have inj (j) : Function.Injective (rows j) := by
    intro u v huv
    have x : F j u = F j v := Prod.ext huv ((sideF j u).trans (sideF j v).symm)
    exact Fin.ext ((rank j u).symm.trans ((congrArg (pos k) x).trans (rank j v)))
  have mon : Monotone times := by
    intro i j h
    apply stamp_le (e:=E i) (f:=E j)
    by_contra! d
    have lt : num k r (stamp (E j)) < num k r (stamp (E i)) := total_strict (hit j) d
    rw [idx,idx] at lt
    exact lt.not_ge h
  have agree (j i) : tag (rows j i) = tag (rows j 0) ∧
      pairCoord (b j) (P (rows j i))=pairCoord (b j) (P (rows j 0)) ∧
      pairCoord (c j) (Q (rows j i))=pairCoord (c j) (Q (rows j 0)) := by
    have d := (key_eq hq ((same j i).trans (same j 0).symm)).2
    rw [sideF,sideF] at d; exact d
  have cover (i : Fin M) (h : ¬ LightAt tag P Q r i) :
      ∃ j : Fin N, times j ≤ i ∧ tag i=tag (rows j 0) ∧
      pairCoord (b j) (P i)=pairCoord (b j) (P (rows j 0)) ∧
      pairCoord (c j) (Q i)=pairCoord (c j) (Q (rows j 0)) := by
    rw [light_iff hq] at h
    push Not at h
    obtain ⟨a,d,h⟩ := h
    obtain ⟨j,_,_,ok⟩ := pick i a d h
    exact ⟨j,ok⟩
  let B : Batches tag P Q r N := ⟨b,c,rows,inj,times,mon,fun j i => stamp_le (prev j i),
    fun j i => (agree j i).1,fun j i => (agree j i).2.1,fun j i => (agree j i).2.2,cover⟩
  obtain ⟨size,_,occs,marks,log⟩ := data
  have words (j) : z.mem (3*n^4+j.val) = label B j ∧
      z.mem (3*n^4+4*n^2+j.val) = (B.endTime j).val ∧
      z.mem (2*n^4+4*n^3+label B j) = j.val+1 := by
    have d : label B j=k (E j) := ids j
    rw [d,←idx]
    exact log _ (early j) (hit j)
  refine ⟨N,B,size,volume k r,fun j => (words j).1,fun j => (words j).2.1,?_,
    fun j => (words j).2.2,?_,rfl,
    fun j => ⟨hit j,idx j,fun i => ⟨F j i,rfl,same j i,rank j i⟩⟩,marks⟩
  · intro j i
    have d : label B j=k (F j i) := (ids j).trans (same j i).symm
    rw [d,←rank j i]; exact occs _ (stamp_lt _)
  intro i
  rcases marks i with ⟨m,h⟩ | ⟨a,d,m,_,h,_⟩
  · exact Or.inl ⟨(light_iff hq _).mpr (fun b c => h b c (stamp_lt _)),m⟩
  obtain ⟨j,rfl,rfl,ok⟩ := pick i a d h
  exact Or.inr ⟨fun ht => h.not_gt ((light_iff hq _).mp ht _ _),j,m,ok⟩

end XYSort.RAM.Gap.Batch
end

-- Solutions.UnionForest
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N a x y i j k h r : ℕ} {s z : Data}
theorem Walk.start (w : Walk s a N x r h) : x<N := by
  cases w <;> assumption

theorem Walk.root (w : Walk s a N x r h) : r<N ∧ parent s a r=r := by
  induction w with
  | stop hr hp => exact ⟨hr,hp⟩
  | more _ _ _ _ ih => exact ih

theorem Walk.move (w : Walk s a N x r h) (eq : ∀ i < N, parent z a i=parent s a i) :
    Walk z a N x r h := by
  induction w with
  | stop hr hp => exact .stop hr ((eq _ hr).trans hp)
  | more hx hp ne _ ih => exact .more hx ((eq _ hx).trans hp) ne ih

theorem Walk.link (w : Walk s a N x r h) (hi : parent s a i=i)
    (hj : j<N) (pj : parent s a j=j) (diff : i≠j)
    (eq : ∀ t < N, parent z a t=if t=i then j else parent s a t) :
    Walk z a N x (if r=i then j else r) (if r=i then h+1 else h) := by
  induction w with
  | @stop r hr hp =>
    by_cases e : r=i
    · subst r
      simp only [if_true]
      exact .more hr ((eq _ hr).trans (if_pos rfl)) diff
        (.stop hj ((eq _ hj).trans ((if_neg (Ne.symm diff)).trans pj)))
    · simp only [if_neg e]
      exact .stop hr ((eq _ hr).trans ((if_neg e).trans hp))
  | @more x y r h hx hp ne _ ih =>
    have other : x≠i := by rintro rfl; exact ne (hi.symm.trans hp)
    have next := Walk.more hx ((eq _ hx).trans ((if_neg other).trans hp)) ne ih
    split_ifs at next ⊢ <;> assumption

variable {V I : Type} [DecidableEq V] [Fintype V] {enc : V ≃ Fin N}
    {f : V → ℕ} {S T : Forest.State V I} {u v : V} {c : I → ℤ}
theorem Represents.root (ok : Represents s a enc S f) (x : V) :
    f x<N ∧ parent s a (f x)=f x := by
  obtain ⟨_,w,_⟩ := ok.paths x
  exact w.root

theorem Represents.limit (ok : Represents s a enc S f) (x : V) :
    weight s a (f x) ≤ N :=
  (ok.bound x).trans ((card_le_univ _).trans_eq ((Fintype.card_congr enc).trans (Fintype.card_fin N)))

theorem Represents.move (ok : Represents s a enc S f)
    (mem : ∀ t, a≤t → t<a+4*N → z.mem t=s.mem t) : Represents z a enc S f := by
  have eq (x : V) : weight z a (f x)=weight s a (f x) := by
    have := (ok.root x).1
    unfold weight addr
    exact mem _ (by omega) (by omega)
  refine ⟨fun x => ?_,ok.same,fun x => (eq x).trans_le (ok.bound x)⟩
  obtain ⟨h,w,b⟩ := ok.paths x
  exact ⟨h,w.move (by intro i hi; unfold parent addr; exact mem _ (by omega) (by omega)),b.trans_eq (eq x).symm⟩

theorem Represents.transfer (ok : Represents s a enc S f)
    (eq : ∀ x y, S.name x=S.name y ↔ T.name x=T.name y) : Represents s a enc T f := by
  refine ⟨ok.paths,fun x y => (ok.same x y).trans (eq x y),?_⟩
  intro x
  have same : block S x=block T x := by ext i; simp only [block,mem_filter,eq]
  rw [←same]; exact ok.bound x

theorem initial {g : V → I → ℤ} (mem : ∀ i < N, parent s a i=i ∧ weight s a i=1)
    (enc : V ≃ Fin N) : Realizes s a enc ⟨id,g⟩ := by
  refine ⟨fun x => (enc x).val,fun x =>
    ⟨0,.stop (enc x).isLt (mem _ (enc x).isLt).1,by rw [(mem _ (enc x).isLt).2]; decide⟩,
      fun x y => ?_,fun x => ?_⟩
  · exact ⟨fun e => enc.injective (Fin.ext e),fun e => congrArg (fun i => (enc i).val) e⟩
  · rw [(mem _ (enc x).isLt).2]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [Fintype V] in
theorem flip_eq (S : Forest.State V I) (u v : V) (c : I → ℤ) (x y : V) :
    (join S u v c).name x=(join S u v c).name y ↔
    (join S v u c).name x=(join S v u c).name y := by
  have one (u v : V) (eq : (join S u v c).name x=(join S u v c).name y) :
      (join S v u c).name x=(join S v u c).name y := by
    rcases cases_join eq with h|⟨_,hx,hy⟩|⟨_,hy,hx⟩
    · exact (preserve h).1
    · exact (preserve hx).1.trans ((joined S v u c).symm.trans (preserve hy).1.symm)
    · exact (preserve hx).1.trans ((joined S v u c).trans (preserve hy).1.symm)
  exact ⟨one u v,one v u⟩

theorem Represents.add_limit (ok : Represents s a enc S f) (ne : f u≠f v) :
    weight s a (f u)+weight s a (f v) ≤ N := by
  have diff : S.name u≠S.name v := fun e => ne ((ok.same u v).mpr e)
  have add := block_add (c:=fun _ => 0) (x:=u) (y:=v) diff rfl rfl
  exact ((Nat.add_le_add (ok.bound u) (ok.bound v)).trans add).trans
    ((card_le_univ _).trans_eq ((Fintype.card_congr enc).trans (Fintype.card_fin N)))

theorem Represents.merge (ok : Represents s a enc S f) (ne : f u≠f v)
    (le : weight s a (f u) ≤ weight s a (f v))
    (up : ∀ i < N, parent z a i = if i=f u then f v else parent s a i)
    (sz : ∀ i < N, weight z a i =
      if i=f v then weight s a (f u)+weight s a (f v) else weight s a i)
    (c : I → ℤ) : Realizes z a enc (join S u v c) := by
  let r (x : V) := if f x=f u then f v else f x
  have diff : S.name u≠S.name v := fun e => ne ((ok.same u v).mpr e)
  refine ⟨r,?_,?_,?_⟩
  · intro x
    obtain ⟨h,w,b⟩ := ok.paths x
    obtain ⟨hv,pv⟩ := ok.root v
    have path := w.link (ok.root u).2 hv pv ne up
    refine ⟨_,path,?_⟩
    unfold r
    split
    next e =>
      rw [sz _ hv,if_pos rfl,pow_succ]
      rw [e] at b
      omega
    next e =>
      rw [sz _ (ok.root x).1]
      split
      next he => rw [he] at b; omega
      exact b
  · intro x y
    simp only [r,join,if_neg diff]
    simp only [←ok.same]
    split_ifs <;> exact ok.same _ _
  · intro x
    unfold r
    by_cases e : f x=f u
    · rw [if_pos e,sz _ (ok.root v).1,if_pos rfl]
      have h := ok.bound x
      rw [e] at h
      exact (Nat.add_le_add h (ok.bound v)).trans (block_add diff ((ok.same x u).mp e) rfl)
    rw [if_neg e,sz _ (ok.root x).1]
    split
    next he =>
      have h := ok.bound x
      rw [he] at h
      have same : block (join S u v c) u = block (join S u v c) x := by
        have e' : (join S u v c).name u=(join S u v c).name x :=
          (joined S u v c).trans (preserve ((ok.same x v).mp he)).1.symm
        unfold block; rw [e']
      rw [←same]
      have sameOld : block S x=block S v := by unfold block; rw [(ok.same x v).mp he]
      rw [sameOld] at h
      exact (Nat.add_le_add (ok.bound u) h).trans (block_add diff rfl rfl)
    exact (ok.bound x).trans (card_le_card (block_grow _ _ _ _ _))

end XYSort.RAM.UF
end

-- Solutions.UnionFind
section
namespace XYSort.RAM.UF
open MS
variable {N a x y r h n : ℕ} {s z : Data}
theorem base_eq {k : ℕ} (b : Base n s) (m : Stable s z k) : Base n z :=
  ⟨(m 0 (by omega)).trans b.1,(m 1 (by omega)).trans b.2.1,(m 9 (by omega)).trans b.2.2⟩

variable (P : Program) (X Y : Fin n → ℝ)
private theorem parent_run (tape : ℕ → Fin (radix P n))
    (space : a+4*N<radix P n) (hx : x<N) (hy : y<N) (hp : parent s a x=y)
    (r20 : s.reg 20=a) (r3 : s.reg 3=x) :
    ∃ z, Exec P X Y tape (straight loadParent) s 4 z ∧ z.mem=s.mem ∧ Stable s z 5 ∧
      z.reg 3=x ∧ z.reg 4=y := by
  have b4 : 4<radix P n := by omega
  have bx : 4*x<radix P n := by omega
  have ba : a+4*x<radix P n := by omega
  have by' : y<radix P n := by omega
  unfold parent addr at hp
  refine ⟨_,straight_exec P X Y loadParent tape s,rfl,?_,r3,?_⟩
  · intro j hj
    simp only [loadParent,calculate,Prim.eval,Data.write,show j≠5 by omega,show j≠4 by omega,if_false]
  simp (config := {decide := true}) only [loadParent,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r20,r3,Nat.mod_eq_of_lt b4,Nat.mod_eq_of_lt bx,Nat.mod_eq_of_lt ba,hp,
    Nat.mod_eq_of_lt by']

private theorem up_run (tape : ℕ → Fin (radix P n))
    (space : a+4*N<radix P n) (hx : x<N) (hy : y<N) (hp : parent s a x=y)
    (base : Base n s) (r20 : s.reg 20=a) (r3 : s.reg 3=x) (r6 : s.reg 6=1) :
    ∃ t ≤ 8, ∃ z, Exec P X Y tape up s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 3=y ∧ z.reg 6=(if x=y then 0 else 1) := by
  obtain ⟨v,ev,mv,sv,v3,v4⟩ := parent_run P X Y tape space hx hy hp r20 r3
  let w := dropTape tape 4
  by_cases eq : x=y
  · have e : Exec P X Y w progress v 3 (v.write (radix P n) 6 0) :=
      .ifTrue (by omega) (.ifTrue (by omega) (.prim _))
    refine ⟨_,by decide,_,.seq ev e,mv,?_,v3.trans eq,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠6 by omega)]; exact sv j (by omega)
    · simp [Data.write,eq]
  have path : ∃ u ≤ 4, Exec P X Y w progress v u
      (v.write (radix P n) 3 (v.reg 4+v.reg 9)) := by
    by_cases h : x≤y
    · exact ⟨4,by decide,.ifTrue (by omega) (.ifFalse (by omega) (.prim _))⟩
    · exact ⟨3,by decide,.ifFalse (by omega) (.prim _)⟩
  obtain ⟨u,hu,eu⟩ := path
  refine ⟨4+u,by omega,_,.seq ev eu,mv,?_,?_,?_⟩
  · intro j hj; simp only [Data.write,if_neg (show j≠3 by omega)]; exact sv j (by omega)
  · change (v.reg 4+v.reg 9)%radix P n=y
    rw [sv 9 (by decide),base.2.2,v4,add_zero,Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg eq]; exact (sv 6 (by decide)).trans r6

theorem ascend_run (tape : ℕ → Fin (radix P n)) (w : Walk s a N x r h)
    (space : a+4*N<radix P n) (base : Base n s) (r20 : s.reg 20=a)
    (r3 : s.reg 3=x) (r6 : s.reg 6=1) :
    ∃ t ≤ 10*(h+1)+2, ∃ z, Exec P X Y tape ascend s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 3=r := by
  induction h generalizing tape s x with
  | zero =>
    cases w with
    | stop hr hp =>
      obtain ⟨u,hu,v,ev,mv,sv,v3,v6⟩ := up_run P X Y (dropTape tape 1) space hr hr hp base r20 r3 r6
      rw [if_pos rfl] at v6
      have v1 := (sv 1 (by decide)).trans base.2.1
      exact ⟨1+u+1+2,by omega,v,.whileTrue (by rw [base.2.1,r6]) ev (.whileFalse (by omega)),mv,sv,v3⟩
  | succ h ih =>
    cases w with
    | more hx hp ne rest =>
      obtain ⟨u,hu,v,ev,mv,sv,v3,v6⟩ := up_run P X Y (dropTape tape 1) space hx rest.start hp base r20 r3 r6
      rw [if_neg ne] at v6
      have w' := rest.move (z:=v) (fun _ _ => congrFun mv _)
      obtain ⟨t,ht,z,ez,mz,sz,z3⟩ := ih (dropTape tape (1+u+1)) w' (base_eq base sv)
        ((sv 20 (by decide)).trans r20) v3 v6
      exact ⟨1+u+1+t,by omega,z,.whileTrue (by rw [base.2.1,r6]) ev ez,
        mz.trans mv,fun j hj => (sz j hj).trans (sv j hj),z3⟩

theorem findRoot_run (tape : ℕ → Fin (radix P n)) (j : ℕ) (w : Walk s a N x r h)
    (space : a+4*N<radix P n) (base : Base n s) (r20 : s.reg 20=a) (idx : s.reg j=x) :
    ∃ t ≤ 10*h+14, ∃ z, Exec P X Y tape (findRoot j) s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 3=r := by
  let v := calculate P X Y tape s (beginAt j)
  have hx := w.start
  have st : Stable s v 6 := by
    intro k hk; simp only [v,beginAt,calculate,Prim.eval,Data.write,
      show k≠3 by omega,show k≠6 by omega,if_false]
  have v3 : v.reg 3=x := by
    simp [v,beginAt,calculate,Prim.eval,Data.write,Op.eval,idx,base.2.2,
      Nat.mod_eq_of_lt (show x<radix P n by omega)]
  have v6 : v.reg 6=1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨u,hu,z,ez,mz,sz,hz⟩ := ascend_run P X Y (dropTape tape 2)
    (w.move (z:=v) (fun _ _ => rfl)) space (base_eq base st) ((st 20 (by decide)).trans r20) v3 v6
  exact ⟨2+u,by omega,z,.seq (straight_exec P X Y (beginAt j) tape s) ez,mz,
    fun k hk => (sz k hk).trans (st k hk),hz⟩

end XYSort.RAM.UF
end

-- Solutions.UnionStart
section
namespace XYSort.RAM.UF
open MS
variable {N a x n : ℕ} {s z : Data}
def EmptyCell (s : Data) (a i : ℕ) :=
  parent s a i=i ∧ weight s a i=1 ∧ s.mem (addr a i+2)=0 ∧ s.mem (addr a i+3)=0

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
set_option maxHeartbeats 650000 in
private theorem singleton_run (space : a+4*N<radix P n) (hx : x<N)
    (base : Base n s) (r20 : s.reg 20=a) (r2 : s.reg 2=1+x) :
    ∃ z, Exec P X Y tape (straight singleton) s 11 z ∧ Stable s z 4 ∧ z.reg 2=s.reg 2 ∧
      Frame s z (addr a x) 4 ∧ EmptyCell z a x := by
  have h4 : 4<radix P n := by omega
  have hx' : 4*x<radix P n := by omega
  have ha0 : a+4*x<radix P n := by omega
  have ha1 : a+4*x+1<radix P n := by omega
  have ha2 : a+4*x+1+1<radix P n := by omega
  have ha3 : a+4*x+1+1+1<radix P n := by omega
  have sub : (1+x+radix P n-1)%radix P n = x := by
    rw [show 1+x+radix P n-1=x+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let v := calculate P X Y tape s singleton
  have mem (j : ℕ) : v.mem j =
      if j=addr a x+3 then 0 else if j=addr a x+2 then 0 else
      if j=addr a x+1 then 1 else if j=addr a x then x else s.mem j := by
    simp (config := {decide := true}) only [v,singleton,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_true,if_false,r2,r20,base.2.1,base.2.2,sub,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt hx',
      Nat.mod_eq_of_lt ha0,Nat.mod_eq_of_lt ha1,Nat.mod_eq_of_lt ha2,Nat.mod_eq_of_lt ha3,addr]
    rfl
  refine ⟨v,straight_exec P X Y singleton tape s,?_,rfl,?_,?_⟩
  · intro j hj
    simp only [v,singleton,calculate,Prim.eval,Data.write,Data.store,show j≠3 by omega,show j≠4 by omega,
      if_false]
  · intro i hi; rw [mem]; split_ifs <;> first | rfl | omega
  · simp only [EmptyCell,parent,weight,mem]
    split_ifs <;> omega

theorem init_run (s : Data) (space : a+4*N+1 < radix P n) (base : Base n s)
    (r20 : s.reg 20=a) (r21 : s.reg 21=N) :
    ∃ t ≤ 14*N+3, ∃ z, Exec P X Y tape init s t z ∧ Stable s z 4 ∧
      Frame s z a (4*N) ∧ ∀ i < N, EmptyCell z a i := by
  let I (i : ℕ) (v : Data) := Stable s v 4 ∧ Frame s v a (4*N) ∧ ∀ j < i, EmptyCell v a j
  let v := s.write (radix P n) 2 1
  have iv : I 0 v := by
    refine ⟨?_,fun _ _ => rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠2 by omega)]
  have body (i : ℕ) (hi : i<N) (y : Data) (w : ℕ → Fin (radix P n))
      (idx : y.reg 2=1+i) (last : y.reg 21=1+N-1) (one : y.reg 1=1) (inv : I i y) :
      ∃ u z, Exec P X Y w (straight singleton) y u z ∧ 0≤u ∧ u≤11 ∧
      z.reg 2=1+i ∧ z.reg 21=1+N-1 ∧ z.reg 1=1 ∧
      I (i+1) (z.write (radix P n) 2 (1+i+1)) := by
    obtain ⟨sy,my,done⟩ := inv
    obtain ⟨z,ez,sz,z2,mz,new⟩ := singleton_run P X Y w (by omega) hi (base_eq base sy)
      ((sy 20 (by decide)).trans r20) idx
    refine ⟨11,z,ez,by decide,le_rfl,z2.trans idx,(sz 21 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠2 by omega)]
      exact (sz j hj).trans (sy j hj)
    · intro j hj
      exact (mz j (by unfold addr; omega)).trans (my j hj)
    · intro j hj
      change EmptyCell z a j
      by_cases eq : j=i
      · rw [eq]; exact new
      unfold EmptyCell parent weight
      unfold addr at mz ⊢
      rw [mz _ (by omega),mz _ (by omega),mz _ (by omega),mz _ (by omega)]
      exact done _ (by omega)
  obtain ⟨t,z,ez,_,cost,_,_,_,stable,frame,cells⟩ :=
    exec_range_bounds (cur:=2) (last:=21) (one:=1) (base:=1) (m:=N) P X Y (dropTape tape 1)
      v (straight singleton) I (fun _ => 0) (fun _ => 11)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (show s.reg 21=1+N-1 by omega) base.2.1 iv body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 2 1)) ez,stable,frame,cells⟩

end XYSort.RAM.UF
end

-- Solutions.UnionTest
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
theorem Represents.short (ok : Represents s a enc S f) (x : V) (small : N≤4*n) :
    ∃ h≤ell n+1, Walk s a N (enc x).val (f x) h := by
  obtain ⟨h,w,b⟩ := ok.paths x
  have e : 2*n≤2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨h,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_,w⟩
  have := ok.limit x
  rw [pow_succ]
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem mark_run (pos : 1<radix P n) (r7 : s.reg 7=x) (r3 : s.reg 3=y) :
    ∃ t ≤ 4, Exec P X Y tape mark s t (s.write (radix P n) 2 (if x=y then 0 else 1)) ∧
      (s.write (radix P n) 2 (if x=y then 0 else 1)).reg 2=(if x=y then 0 else 1) := by
  by_cases eq : x=y
  · simp only [if_pos eq]
    exact ⟨3,by decide,.ifTrue (by omega) (.ifTrue (by omega) (.prim _)),Nat.zero_mod _⟩
  rw [if_neg eq]
  by_cases le : x≤y
  · exact ⟨4,by decide,.ifTrue (by omega) (.ifFalse (by omega) (.prim _)),Nat.mod_eq_of_lt pos⟩
  · exact ⟨3,by decide,.ifFalse (by omega) (.prim _),Nat.mod_eq_of_lt pos⟩

theorem Represents.test_run (ok : Represents s a enc S f) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s) (u v : V)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc u).val) (r22 : s.reg 22=(enc v).val) :
    ∃ t ≤ 20*ell n+53, ∃ z, Exec P X Y tape test s t z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      z.reg 7=f u ∧ z.reg 3=f v ∧ z.reg 2=(if f u=f v then 0 else 1) := by
  obtain ⟨h,hb,hu⟩ := ok.short u small
  obtain ⟨k,kb,hv⟩ := ok.short v small
  have size := (ok.root u).1
  obtain ⟨t,ht,w,ew,mw,sw,w3⟩ := findRoot_run P X Y tape 21 hu space base r20 r21
  let y := w.write (radix P n) 7 (w.reg 3+w.reg 9)
  have ey : Exec P X Y (dropTape tape t) (.bin 7 .add 3 9) w 1 y := .prim _
  have my : y.mem=s.mem := mw
  have sy : Stable s y 7 := by
    intro i hi; simp only [y,Data.write,if_neg (show i≠7 by omega)]
    exact sw i (by omega)
  have y7 : y.reg 7=f u := by
    change (w.reg 3+w.reg 9)%radix P n=f u
    rw [sw 9 (by decide),base.2.2,w3,add_zero,Nat.mod_eq_of_lt (by omega)]
  let tape' := dropTape (dropTape tape t) 1
  obtain ⟨l,hl,r,er,mr,sr,r3⟩ := findRoot_run P X Y tape' 22
    (hv.move (z:=y) (fun _ _ => congrFun my _)) space (base_eq base sy)
    ((sy 20 (by decide)).trans r20) ((sy 22 (by decide)).trans r22)
  have r7 := (sr 7 (by decide)).trans y7
  obtain ⟨b,hb',ez,z2⟩ := mark_run P X Y (dropTape tape' l) (by omega) r7 r3
  refine ⟨t+(1+(l+b)),by omega,_,.seq ew (.seq ey (.seq er ez)),mr.trans my,?_,r7,r3,z2⟩
  intro i hi; simp only [Data.write,if_neg (show i≠2 by omega)]
  exact (sr i (by omega)).trans (sy i hi)

theorem test_run (ok : Realizes s a enc S) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s) (u v : V)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc u).val) (r22 : s.reg 22=(enc v).val) :
    ∃ t ≤ 20*ell n+53, ∃ z, Exec P X Y tape test s t z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      z.reg 2=(if S.name u=S.name v then 0 else 1) := by
  obtain ⟨f,h⟩ := ok
  obtain ⟨t,ht,z,ez,mz,sz,_,_,z2⟩ := h.test_run P X Y tape small space base u v r20 r21 r22
  exact ⟨t,ht,z,ez,mz,sz,by simpa [h.same u v] using z2⟩

end XYSort.RAM.UF
end

-- Solutions.UnionLink
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n t b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
def Changed (s z : Data) (a x y t b : ℕ) := ∀ i, z.mem i =
  if i=addr a y+1 then weight s a x+weight s a y else
  if i=addr a x+3 then b else
  if i=addr a x+2 then t else
  if i=addr a x then y else s.mem i

theorem Changed.parent_eq (h : Changed s z a x y t b) (i : ℕ) :
    parent z a i=if i=x then y else parent s a i := by
  unfold parent; rw [h]; unfold addr; split_ifs <;> omega

theorem Changed.size_eq (h : Changed s z a x y t b) (i : ℕ) :
    weight z a i=if i=y then weight s a x+weight s a y else weight s a i := by
  change z.mem _=_
  rw [h]
  unfold weight addr
  split_ifs <;> omega

theorem Changed.ticket (h : Changed s z a x y t b) :
    z.mem (addr a x+2)=t ∧ z.mem (addr a x+3)=b := by
  rw [h,h]; unfold addr; split_ifs <;> omega

theorem Changed.other (h : Changed s z a x y t b) {i : ℕ} (hi : i≠x) :
    z.mem (addr a i+2)=s.mem (addr a i+2) ∧ z.mem (addr a i+3)=s.mem (addr a i+3) := by
  rw [h,h]; unfold addr; split_ifs <;> omega

theorem Changed.frame (h : Changed s z a x y t b) (hx : x<N) (hy : y<N) :
    Frame s z a (4*N) := by
  intro i hi; rw [h]; unfold addr; split_ifs <;> omega

theorem Changed.move {r : Data} (h : Changed s z a x y t b) (m : s.mem=r.mem) :
    Changed r z a x y t b := by
  intro i; rw [h]; unfold weight; rw [m]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem fetch_run (base : Base n s) (space : a+4*N<radix P n)
    (hx : x<N) (hy : y<N) (wx : weight s a x ≤ N) (wy : weight s a y ≤ N)
    (r7 : s.reg 7=x) (r3 : s.reg 3=y) (r20 : s.reg 20=a) :
    ∃ z, Exec P X Y tape (straight fetch) s 9 z ∧ z.mem=s.mem ∧ Stable s z 13 ∧
      z.reg 2=s.reg 2 ∧ z.reg 3=y ∧ z.reg 7=x ∧ z.reg 10=addr a x ∧ z.reg 11=addr a y ∧
      z.reg 12=weight s a x ∧ z.reg 13=weight s a y := by
  have h4 : 4 < radix P n := by omega
  have mx : 4*x < radix P n := by omega
  have my : 4*y < radix P n := by omega
  have ax : a+4*x < radix P n := by omega
  have ay : a+4*y < radix P n := by omega
  have ax' : a+4*x+1 < radix P n := by omega
  have ay' : a+4*y+1 < radix P n := by omega
  have wx' : s.mem (a+4*x+1) < radix P n := wx.trans_lt (by omega)
  have wy' : s.mem (a+4*y+1) < radix P n := wy.trans_lt (by omega)
  refine ⟨_,straight_exec P X Y fetch tape s,rfl,?_,rfl,r3,r7,?_⟩
  · intro i hi
    simp only [fetch,calculate,Prim.eval,Data.write,show i≠5 by omega,show i≠10 by omega,
      show i≠11 by omega,show i≠12 by omega,show i≠13 by omega,if_false]
  simp (config := {decide := true}) only [fetch,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r7,r3,r20,base.2.1,weight,addr,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt mx,
    Nat.mod_eq_of_lt my,Nat.mod_eq_of_lt ax,Nat.mod_eq_of_lt ay,Nat.mod_eq_of_lt ax',
    Nat.mod_eq_of_lt ay',Nat.mod_eq_of_lt wx',Nat.mod_eq_of_lt wy',and_self]

private theorem push_run {c p j dir : ℕ} (hp : p≠14) (hd : dir≠14) (base : Base n s)
    (space : a+4*N<radix P n) (hx : x<N) (hy : y<N)
    (fit : weight s a x+weight s a y ≤ N)
    (rc : s.reg c=addr a x) (rp : s.reg p=addr a y) (rj : s.reg j=y)
    (rd : s.reg dir=b) (r23 : s.reg 23=t)
    (sum : s.reg 12+s.reg 13=weight s a x+weight s a y) :
    ∃ z, Exec P X Y tape (straight (push c p j dir)) s 9 z ∧ Stable s z 15 ∧
      z.reg 2=s.reg 2 ∧ Changed s z a x y t b := by
  have ax1 : addr a x+1 < radix P n := by unfold addr; omega
  have ax2 : addr a x+1+1 < radix P n := by unfold addr; omega
  have ax3 : addr a x+1+1+1 < radix P n := by unfold addr; omega
  have ay1 : addr a y+1 < radix P n := by unfold addr; omega
  have hw : weight s a x+weight s a y < radix P n := by omega
  refine ⟨_,straight_exec P X Y (push c p j dir) tape s,?_,rfl,?_⟩
  · intro i hi
    simp only [push,calculate,Prim.eval,Data.write,Data.store,show i≠14 by omega,
      show i≠15 by omega,if_false]
  intro i
  simp (config := {decide := true}) only [push,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,if_neg hd,if_neg hp,base.2.1,rc,rp,rj,rd,r23,sum,Nat.mod_eq_of_lt ax1,
    Nat.mod_eq_of_lt ax2,Nat.mod_eq_of_lt ax3,Nat.mod_eq_of_lt ay1,Nat.mod_eq_of_lt hw]

def Attached (s z : Data) (a x y t : ℕ) :=
  (weight s a x ≤ weight s a y ∧ Changed s z a x y t 1) ∨
  (weight s a y ≤ weight s a x ∧ Changed s z a y x t 0)

theorem attach_run (base : Base n s) (space : a+4*N<radix P n)
    (hx : x<N) (hy : y<N) (fit : weight s a x+weight s a y ≤ N)
    (r7 : s.reg 7=x) (r3 : s.reg 3=y) (r20 : s.reg 20=a) (r23 : s.reg 23=t) :
    ∃ u ≤ 20, ∃ z, Exec P X Y tape attach s u z ∧ Stable s z 15 ∧
      z.reg 2=s.reg 2 ∧ Attached s z a x y t := by
  obtain ⟨v,ev,mv,sv,v2,v3,v7,v10,v11,v12,v13⟩ :=
    fetch_run P X Y tape base space hx hy (by omega) (by omega) r7 r3 r20
  have vx : weight v a x=weight s a x := congrFun mv _
  have vy : weight v a y=weight s a y := congrFun mv _
  have v23 := (sv 23 (by decide)).trans r23
  let w := dropTape (dropTape tape 9) 1
  by_cases le : v.reg 12≤v.reg 13
  · obtain ⟨z,ez,sz,z2,changed⟩ := push_run P X Y w (by decide) (by decide)
      (base_eq base sv) space hx hy (by omega) v10 v11 v3 (base_eq base sv).2.1 v23 (by omega)
    exact ⟨19,by decide,z,.seq ev (.ifTrue le ez),
      fun i hi => (sz i hi).trans (sv i (by omega)),z2.trans v2,Or.inl ⟨by omega,changed.move mv⟩⟩
  · obtain ⟨z,ez,sz,z2,changed⟩ := push_run P X Y w (by decide) (by decide)
      (base_eq base sv) space hy hx (by omega) v11 v10 v7 (base_eq base sv).2.2 v23 (by omega)
    exact ⟨20,by decide,z,.seq ev (.ifFalse le ez),
      fun i hi => (sz i hi).trans (sv i (by omega)),z2.trans v2,Or.inr ⟨by omega,changed.move mv⟩⟩

end XYSort.RAM.UF
end

-- Solutions.UnionInsert
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n t b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
def Frozen (s z : Data) (a N : ℕ) := ∀ i < N, parent s a i≠i →
  parent z a i=parent s a i ∧ z.mem (addr a i+2)=s.mem (addr a i+2) ∧
  z.mem (addr a i+3)=s.mem (addr a i+3)

theorem Changed.frozen (h : Changed s z a x y t b) (px : parent s a x=x) :
    Frozen s z a N := by
  intro i _ diff
  have ne : i≠x := by rintro rfl; contradiction
  exact ⟨(h.parent_eq i).trans (if_neg ne),h.other ne⟩

theorem Changed.recorded (h : Changed s z a x y t b) (hx : x<N)
    (px : parent s a x=x) (diff : x≠y) (k : ℕ) :
    Recorded z a N k ↔ Recorded s a N k ∨ k=t := by
  constructor
  · rintro ⟨i,hi,child,val⟩
    by_cases same : i=x
    · subst i; exact Or.inr (val.symm.trans h.ticket.1)
    rw [h.parent_eq,if_neg same] at child
    exact Or.inl ⟨i,hi,child,(h.other same).1.symm.trans val⟩
  · rintro (⟨i,hi,child,val⟩|rfl)
    · obtain ⟨ptr,word,_⟩ := h.frozen px i hi child
      exact ⟨i,hi,fun e => child (ptr.symm.trans e),word.trans val⟩
    · exact ⟨x,hx,by rw [h.parent_eq,if_pos rfl]; exact diff.symm,h.ticket.1⟩

def Inserted (s z : Data) (a N t : ℕ) (accepted : Prop) :=
  Frame s z a (4*N) ∧ Frozen s z a N ∧
  (∀ k, Recorded z a N k ↔ Recorded s a N k ∨ k=t ∧ accepted) ∧
  (¬accepted → z.mem=s.mem) ∧
  (accepted → ∃ i < N, parent s a i=i ∧ parent z a i≠i ∧ z.mem (addr a i+2)=t ∧
    z.mem (addr a i+3)≤1)

theorem Changed.inserted {accepted : Prop} (h : Changed s z a x y t b)
    (hx : x<N) (hy : y<N) (px : parent s a x=x) (diff : x≠y) (dir : b≤1)
    (acc : accepted) : Inserted s z a N t accepted := by
  refine ⟨h.frame hx hy,h.frozen px,fun k => ?_,fun hn => (hn acc).elim,fun _ =>
    ⟨x,hx,px,by rw [h.parent_eq,if_pos rfl]; exact diff.symm,h.ticket.1,h.ticket.2.trans_le dir⟩⟩
  simpa [acc] using h.recorded hx px diff k

theorem Realizes.move (ok : Realizes s a enc S)
    (mem : ∀ i, a≤ i → i<a+4*N → z.mem i=s.mem i) : Realizes z a enc S := by
  obtain ⟨f,h⟩ := ok
  exact ⟨f,h.move mem⟩

theorem Realizes.transfer {T : Forest.State V I} (ok : Realizes s a enc S)
    (eq : ∀ x y, S.name x=S.name y ↔ T.name x=T.name y) : Realizes s a enc T := by
  obtain ⟨f,h⟩ := ok
  exact ⟨f,h.transfer eq⟩

theorem Represents.attached (ok : Represents s a enc S f) (u v : V) (c : I→ℤ)
    (ne : f u≠f v) (h : Attached s z a (f u) (f v) t) :
    Realizes z a enc (join S u v c) ∧ Inserted s z a N t (S.name u≠S.name v) := by
  obtain ⟨hu,pu⟩ := ok.root u
  obtain ⟨hv,pv⟩ := ok.root v
  have neq : S.name u≠S.name v := fun eq => ne ((ok.same _ _).mpr eq)
  rcases h with ⟨le,h⟩|⟨le,h⟩
  · exact ⟨ok.merge ne le (fun i _ => h.parent_eq i) (fun i _ => h.size_eq i) c,
      h.inserted hu hv pu ne le_rfl neq⟩
  · have rev := ok.merge ne.symm le (fun i _ => h.parent_eq i) (fun i _ => h.size_eq i) c
    exact ⟨rev.transfer (flip_eq S v u c),h.inserted hv hu pv ne.symm (by decide) neq⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem insert_run (ok : Realizes s a enc S) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s) (u v : V) (c : I→ℤ)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc u).val) (r22 : s.reg 22=(enc v).val)
    (r23 : s.reg 23=t) :
    ∃ k ≤ 20*ell n+74, ∃ z, Exec P X Y tape insertEdge s k z ∧ Stable s z 15 ∧
      z.reg 2=(if S.name u=S.name v then 0 else 1) ∧
      Realizes z a enc (join S u v c) ∧ Inserted s z a N t (S.name u≠S.name v) := by
  obtain ⟨f,h⟩ := ok
  obtain ⟨k,hk,w,ew,mw,sw,w7,w3,w2⟩ := h.test_run P X Y tape small space base u v r20 r21 r22
  have bw := base_eq base sw
  by_cases eq : f u=f v
  · have same := (h.same u v).mp eq
    rw [if_pos eq] at w2
    have guard : ¬w.reg 1 ≤ w.reg 2 := by rw [bw.2.1,w2]; decide
    refine ⟨k+2,by omega,w,.seq ew (.ifFalse guard .skip),fun i hi => sw _ (by omega),
      by rw [if_pos same,w2],?_,fun _ _ => congrFun mw _,?_,?_,fun _ => mw,fun ne => (ne same).elim⟩
    · rw [join,if_pos same]
      exact ⟨f,h.move (fun _ _ _ => congrFun mw _)⟩
    · intro j _ _; simp only [parent,mw,and_self]
    · intro i; simp [Recorded,parent,mw,same]
  · have neq : S.name u≠S.name v := fun e => eq ((h.same u v).mpr e)
    rw [if_neg eq] at w2
    have guard : w.reg 1 ≤ w.reg 2 := by rw [bw.2.1,w2]
    have limit := h.add_limit eq
    obtain ⟨l,hl,z,ez,sz,z2,updates⟩ := attach_run P X Y (dropTape (dropTape tape k) 1) bw
      space (h.root u).1 (h.root v).1 (by unfold weight; rw [mw]; exact limit)
      w7 w3 ((sw 20 (by decide)).trans r20) ((sw 23 (by decide)).trans r23)
    have act : Attached s z a (f u) (f v) t := by
      unfold Attached Changed weight at *
      rw [mw] at updates
      exact updates
    exact ⟨k+(1+l),by omega,z,.seq ew (.ifTrue guard ez),
      fun i hi => (sz i hi).trans (sw i (by omega)),by rw [if_neg neq,z2,w2],h.attached u v c eq act⟩

end XYSort.RAM.UF
end

-- Solutions.UnionScan
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a n t b m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ}
theorem AtTime.move (ok : AtTime s a enc l r e t)
    (mem : ∀ i, a≤ i → i<a+4*N → z.mem i=s.mem i) : AtTime z a enc l r e t := by
  refine ⟨ok.1.move mem,fun i => ?_⟩
  rw [←ok.2 i]
  unfold Recorded parent addr
  constructor <;> rintro ⟨j,hj,d,w⟩
  · rw [mem _ (by omega) (by omega)] at d w
    exact ⟨j,hj,d,w⟩
  · exact ⟨j,hj,by rw [mem _ (by omega) (by omega)]; exact d,
      by rw [mem _ (by omega) (by omega)]; exact w⟩

def readEdge : List Prim :=
  [.bin 23 .sub 26 1,.bin 3 .add 23 23,.bin 3 .add 24 3,
   .load 21 3,.bin 3 .add 3 1,.load 22 3]

def batch : Cmd := .seq init (.seq (.const 26 1)
  (rangeLoop 26 25 1 (.seq (straight readEdge) insertEdge)))

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem AtTime.start (s : Data) (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ)
    (space : a+4*N+1 < radix P n) (base : Base n s) (r20 : s.reg 20=a) (r21 : s.reg 21=N) :
    ∃ k ≤ 14*N+3, ∃ z, Exec P X Y tape init s k z ∧ Stable s z 4 ∧ Frame s z a (4*N) ∧
      AtTime z a enc l r e 0 := by
  obtain ⟨k,hk,z,ez,sz,mz,cells⟩ := init_run P X Y tape s space base r20 r21
  refine ⟨k,hk,z,ez,sz,mz,initial (fun i hi => ⟨(cells i hi).1,(cells i hi).2.1⟩) enc,?_⟩
  intro i
  constructor
  · rintro ⟨j,hj,d,_⟩; exact (d (cells j hj).1).elim
  · rintro ⟨h,_⟩; omega

theorem AtTime.step (ok : AtTime s a enc l r e t) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc (l t)).val) (r22 : s.reg 22=(enc (r t)).val)
    (r23 : s.reg 23=t) :
    ∃ k ≤ 20*ell n+74, ∃ z, Exec P X Y tape insertEdge s k z ∧ Stable s z 15 ∧
      (z.reg 2=1 ↔ taken l r e t) ∧ Frame s z a (4*N) ∧ Frozen s z a N ∧
      AtTime z a enc l r e (t+1) := by
  obtain ⟨k,hk,z,ez,sz,z2,rep,changed⟩ := insert_run P X Y tape ok.1 small space base
    _ _ (e t) r20 r21 r22 r23
  refine ⟨k,hk,z,ez,sz,?_,changed.1,changed.2.1,rep,?_⟩
  · rw [z2,taken]; split <;> simp_all
  intro i
  rw [changed.2.2.1 i,ok.2 i]
  change (i<t ∧ taken l r e i ∨ i=t ∧ taken l r e t) ↔ i<t+1 ∧ taken l r e i
  by_cases h : i=t
  · subst i; simp
  · simp [h,show i<t+1 ↔ i<t by omega]

theorem AtTime.query (ok : AtTime s a enc l r e t) (small : N≤4*n)
    (space : a+4*N<radix P n) (base : Base n s) (u v : V)
    (r20 : s.reg 20=a) (r21 : s.reg 21=(enc u).val) (r22 : s.reg 22=(enc v).val) :
    ∃ k ≤ 20*ell n+53, ∃ z, Exec P X Y tape test s k z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      (z.reg 2=0 ↔ Connected l r t u v) ∧ (z.reg 2=1 ↔ ¬ Connected l r t u v) := by
  obtain ⟨k,hk,z,ez,mz,sz,z2⟩ := test_run P X Y tape ok.1 small space base u v r20 r21 r22
  refine ⟨k,hk,z,ez,mz,sz,?_⟩
  rw [z2,connected_iff l r e]
  split <;> simp_all

omit [DecidableEq V] [Fintype V] in
private theorem edge_run (h : Pairs s b enc l r m) (ht : t<m)
    (fn : a+4*N+1<radix P n) (fm : b+2*m<radix P n)
    (base : Base n s) (r24 : s.reg 24=b) (r26 : s.reg 26=1+t) :
    ∃ z, Exec P X Y tape (straight readEdge) s 6 z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ j=20 ∨ 23<j → z.reg j=s.reg j) ∧
      z.reg 21=(enc (l t)).val ∧ z.reg 22=(enc (r t)).val ∧ z.reg 23=t := by
  have sub : (1+t+radix P n-1)%radix P n = t := by
    rw [show 1+t+radix P n-1=t+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have dbl : t+t<radix P n := by omega
  have left : b+(t+t)<radix P n := by omega
  have right : b+(t+t)+1<radix P n := by omega
  have ix := h t ht
  rw [two_mul] at ix
  have xl := (enc (l t)).isLt.trans (by omega : N<radix P n)
  have xr := (enc (r t)).isLt.trans (by omega : N<radix P n)
  refine ⟨_,straight_exec P X Y readEdge tape s,rfl,?_,?_⟩
  · intro j hj; simp only [readEdge,calculate,Prim.eval,Data.write,
      show j≠23 by omega,show j≠21 by omega,show j≠22 by omega,show j≠3 by omega,if_false]
  simp (config := {decide := true}) only [readEdge,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r26,r24,base.2.1,sub,Nat.mod_eq_of_lt dbl,Nat.mod_eq_of_lt left,
    Nat.mod_eq_of_lt right,ix.1,ix.2,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt xr,and_self]

set_option maxHeartbeats 850000 in
theorem batch_run (e : ℕ → I → ℤ) (pairs : Pairs s b enc l r m)
    (small : N≤4*n) (fn : a+4*N+1<radix P n) (fm : b+2*m+1<radix P n)
    (sep : Apart a (4*N) b (2*m)) (base : Base n s) (r20 : s.reg 20=a)
    (r21 : s.reg 21=N) (r24 : s.reg 24=b) (r25 : s.reg 25=m) :
    ∃ t ≤ 14*N+6+(20*ell n+83)*m, ∃ z, Exec P X Y tape batch s t z ∧ Stable s z 26 ∧
      Frame s z a (4*N) ∧ AtTime z a enc l r e m := by
  obtain ⟨k,hk,u,eu,su,mu,ok⟩ := AtTime.start P X Y tape s enc l r e fn base r20 r21
  let inv (i : ℕ) (v : Data) :=
    (∀ j, j<2 ∨ j=9 ∨ j=20 ∨ j=24 ∨ j=25 ∨ 26<j → v.reg j=s.reg j) ∧
    Frame s v a (4*N) ∧ AtTime v a enc l r e i
  let v := u.write (radix P n) 26 1
  have iv : inv 0 v := by
    refine ⟨?_,mu,ok.move (fun _ _ _ => rfl)⟩
    intro j hj
    simp only [v,Data.write,if_neg (show j≠26 by omega)]; exact su _ (by omega)
  have body (i : ℕ) (hi : i<m) (y : Data) (w : ℕ → Fin (radix P n))
      (idx : y.reg 26=1+i) (last : y.reg 25=1+m-1) (one : y.reg 1=1) (iy : inv i y) :
      ∃ t z, Exec P X Y w (.seq (straight readEdge) insertEdge) y t z ∧
        0≤t ∧ t≤20*ell n+80 ∧ z.reg 26=1+i ∧ z.reg 25=1+m-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 26 (1+i+1)) := by
    obtain ⟨sy,my,state⟩ := iy
    have by' : Base n y := base_eq (k:=26) base (fun i hi => sy i (by omega))
    have arr : Pairs y b enc l r m := by
      intro j hj
      unfold Apart at sep
      rw [my _ (by omega),my _ (by omega)]; exact pairs j hj
    obtain ⟨d,ed,md,sd,x1,x2,x3⟩ := edge_run P X Y w arr hi fn (by omega)
      by' ((sy 24 (by decide)).trans r24) idx
    have bd : Base n d := base_eq (k:=23) by' (fun i hi => sd i (by omega))
    have ready := state.move (z:=d) (fun _ _ _ => congrFun md _)
    obtain ⟨t,ht,z,ez,sz,_,mz,_,new⟩ := ready.step P X Y (dropTape w 6) small (by omega) bd
      ((sd 20 (by decide)).trans ((sy 20 (by decide)).trans r20)) x1 x2 x3
    have reg (j : ℕ) (hj : j<2 ∨ j=9 ∨ j=20 ∨ 23<j) :=
      (sz j (by omega)).trans (sd j hj)
    refine ⟨6+t,z,.seq ed ez,by omega,by omega,(reg 26 (by decide)).trans idx,
      (reg 25 (by decide)).trans last,(reg 1 (by decide)).trans one,?_,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠26 by omega)]
      exact (reg j (by omega)).trans (sy j hj)
    · intro j hj; exact (mz j hj).trans ((congrFun md j).trans (my j hj))
    · exact new.move (fun _ _ _ => rfl)
  obtain ⟨t,z,ez,_,cost,_,_,_,stable,frame,done⟩ :=
    exec_range_bounds (cur:=26) (last:=25) (one:=1) (base:=1) (m:=m) P X Y
      (dropTape (dropTape tape k) 1) v (.seq (straight readEdge) insertEdge) inv
      (fun _ => 0) (fun _ => 20*ell n+80) (by decide) (by decide) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)) (by rw [iv.1 25 (by decide),r25]; omega)
      (iv.1 1 (by decide) |>.trans base.2.1) iv body
  rw [rangeCost_const,show 20*ell n+80+3=20*ell n+83 by omega] at cost
  exact ⟨k+(1+t),by omega,z,.seq eu (.seq (.prim (.const 26 1)) ez),
    fun j hj => stable _ (by omega),frame,done⟩

end XYSort.RAM.UF
end

-- Solutions.MixedHints
section
namespace XYSort.RAM.Gap.Propose
open Cross Signed MS
variable {M n K : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n}
theorem data_of_marks [NeZero (lightR n)] (B : Batches tag P Q (lightR n) K)
    (h : Batch.Out s B) (hp : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hq : ∀ i j, tag i = tag j → Q i = Q j → i = j) :
    ∃ D : HeavyData n M K, HeavyOK tag P Q (lightR n) D ∧ Hints s tag P Q D ∧ Chosen B D := by
  by_cases z : K = 0
  · subst K
    refine ⟨⟨∅,∅,fun _ => false,fun _ => false,0,0⟩,⟨by simp,by simp,?_⟩,fun i => Or.inl ?_,
      fun _ => ⟨rfl,rfl⟩,@fun nz => False.elim (nz.out rfl)⟩
    · intro t ht
      obtain ⟨j,_⟩ := B.cover t ht
      exact Fin.elim0 j
    rcases h.mark i with light | ⟨_,k,_⟩
    · exact light
    · exact Fin.elim0 k
  have : NeZero K := ⟨z⟩
  have chooseBatch (t : Fin M) : ∃ k : Fin K, ¬ LightAt tag P Q (lightR n) t →
      s.mem (3*n^4+8*n^2+t.val)=1+Batch.side (B.b k) (B.c k) ∧ B.endTime k ≤ t ∧
      tag t = tag (B.occ k 0) ∧
      pairCoord (B.b k) (P t) = pairCoord (B.b k) (P (B.occ k 0)) ∧
      pairCoord (B.c k) (Q t) = pairCoord (B.c k) (Q (B.occ k 0)) := by
    rcases h.mark t with light | ⟨_,k,word,hk,key,p,q⟩
    · exact ⟨0,fun no => (no light.1).elim⟩
    · exact ⟨k,fun _ => ⟨word,hk,key,p,q⟩⟩
  choose pick hpick using chooseBatch
  refine ⟨⟨B.fresh,B.retainedGaps,B.b ∘ pick,B.c ∘ pick,B.expr ∘ pick,B.shared⟩,
    ⟨B.fresh_card hp hq,B.retained_card,?_⟩,?_,?_⟩
  · intro t ht
    obtain ⟨_,hk,_,hb,hc⟩ := hpick t ht
    refine ⟨B.expr_mass _, B.expr_input _, B.expr_var _,
      fun j hj => B.expr_time _ _ (hk.trans_lt hj), B.expr_local _, ?_⟩
    intro a
    dsimp only [Function.comp_apply]
    rw [B.expr_value]
    unfold Batches.shared term
    rw [hb,hc]
  · intro i
    rcases h.mark i with light | heavy
    · exact Or.inl light
    · exact Or.inr ⟨heavy.1,(hpick i heavy.1).1⟩

  · refine ⟨fun h => (z h).elim,?_⟩
    intro nz
    refine ⟨rfl,rfl,pick,rfl,rfl,rfl,rfl,?_⟩
    intro i hi
    obtain ⟨_,hk,key,hb,hc⟩ := hpick i hi
    refine ⟨hk,?_⟩
    simp only [Batch.label,Batch.key,Function.comp_apply,key,hb,hc]

end XYSort.RAM.Gap.Propose
end

-- Solutions.BatchStep
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n q r t : ℕ} {s z : Data} {k : Event M → ℕ}
theorem spaces (hn : 30 ≤ n) :
    30*n ≤ n^2 ∧ 30*n^2 ≤ n^3 ∧ 30*n^3 ≤ n^4 ∧ 30*n^4 ≤ n^5 ∧ 30*n^5 ≤ n^6 := by
  have h (m : ℕ) : 30*n^m ≤ n^(m+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5⟩

theorem occ_lt {a b : ℕ} (keyB : a < 4*n^3) (posB : b < n^2) : a*n^2+b < 4*n^5 := by
  have h := pack_lt keyB posB
  rwa [show 4*n^3*n^2=4*n^5 by ring] at h

theorem occ_ne {a b c d : ℕ} (hb : b<n^2) (hd : d<n^2) (h : a=c → b≠d) :
    4*n^4+a*n^2+b ≠ 4*n^4+c*n^2+d := by
  intro eq
  rw [add_assoc,add_assoc (4*n^4) (c*n^2)] at eq
  obtain ⟨x,y⟩ := unpack hb hd (Nat.add_left_cancel eq)
  exact h x y

def newMem (n : ℕ) (s : Data) (k : Event M → ℕ) (r : ℕ) (e : Event M) (a : ℕ) : ℕ :=
  let h := num k r (stamp e)
  if e ∈ hits k r ∧ a=2*n^4+4*n^3+k e then h+1 else
  if e ∈ hits k r ∧ a=3*n^4+4*n^2+h then e.1.val else
  if e ∈ hits k r ∧ a=3*n^4+h then k e else
  if r ≤ pos k e+1 ∧ a=3*n^4+8*n^2+e.1.val then 1+side e.2.1 e.2.2 else
  if a=4*n^4+k e*n^2+pos k e then e.1.val else
  if a=2*n^4+k e then pos k e+1 else s.mem a

theorem mark_next {e : Event M} {i : Fin M} {d : ℕ} (old : Mark k r (stamp e) i d) :
    Mark k r (stamp e+1) i
      (if r ≤ pos k e+1 ∧ i=e.1 then 1+side e.2.1 e.2.2 else d) := by
  split
  · obtain ⟨h,rfl⟩ := ‹_ ∧ _›
    exact Or.inr ⟨e.2.1,e.2.2,rfl,by exact Nat.lt_succ_self _,h,fun x y h _ => Nat.le_of_lt_succ h⟩
  next no =>
    rcases old with ⟨eq,lt⟩ | ⟨b,c,d,h,p,last⟩
    · refine Or.inl ⟨eq,fun b c h => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|h
      · exact lt b c h
      · have id := stamp_inj h
        exact lt_of_not_ge fun le => no ⟨id ▸ le,congrArg Prod.fst id⟩
    · refine Or.inr ⟨b,c,d,by omega,p,?_⟩
      intro x y hx hy
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt|heq
      · exact last x y hlt hy
      · have id := stamp_inj heq
        exact False.elim (no ⟨id ▸ hy,congrArg Prod.fst id⟩)

theorem stored_init (hn : 30 ≤ n) (reg : s.reg 35=0) (hm : M ≤ n^2)
    (fresh : ∀ j, 2*n^4 ≤ j → j < 4*n^4 → s.mem j=0) :
    Stored n s k r 0 := by
  obtain ⟨a,b,c,_⟩ := spaces hn
  refine ⟨reg.trans (total_zero _).symm,?_,fun _ h => (Nat.not_lt_zero _ h).elim,?_,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · intro x hx; rw [total_zero];exact fresh _ (by omega) (by omega)
  · intro i; exact Or.inl ⟨fresh _ (by omega) (by omega),fun _ _ h => (Nat.not_lt_zero _ h).elim⟩

theorem stored_move (old : Stored n s k r t) (mem : z.mem = s.mem)
    (reg : z.reg 35 = s.reg 35) : Stored n z k r t := by
  unfold Stored; rw [reg,mem]; exact old

set_option maxHeartbeats 2000000 in
theorem stored_next (hn : 30 ≤ n) (hm : M ≤ n^2) (keys : ∀ f, k f < 4*n^3)
    (occ : ∀ f, pos k f < M) (e : Event M) (old : Stored n s k r (stamp e))
    (reg : z.reg 35 = num k r (stamp e+1)) (mem : ∀ a, z.mem a=newMem n s k r e a) :
    Frame s z (2*n^4) (2*n^4+4*n^5) ∧ Stored n z k r (stamp e+1) := by
  obtain ⟨a,b,c,_,_⟩ := spaces hn
  have ke := keys e
  have pe := (occ e).trans_le hm
  have oe := occ_lt ke pe
  have ne := num_lt k r e
  refine ⟨?_,reg,?_,?_,?_,?_⟩
  · intro j hj
    rw [mem]
    simp only [newMem]
    split_ifs <;> first | rfl | omega
  · intro x hx
    rw [mem,total_next]
    simp only [newMem,mem_bucket]
    by_cases d : k e=x
    · subst x
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_pos rfl,if_pos rfl]
      rfl
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg d,add_zero,old.2.1 x hx]
  · intro f hf
    have pf := (occ f).trans_le hm
    rw [mem]
    simp only [newMem]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hf) with d|d
    · have neq := occ_ne (a:=k f) (c:=k e) pf pe (fun eq => by
        unfold pos
        rw [eq]
        exact ne_of_lt (total_strict (mem_bucket.mpr eq) d))
      rw [if_neg neq,if_neg (by omega),old.2.2.1 _ d]
    · rw [stamp_inj d,if_pos rfl]
  · intro i
    rw [mem]
    simp only [newMem]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    have eq : (3*n^4+8*n^2+i.val = 3*n^4+8*n^2+e.1.val) ↔ i=e.1 := by simp [Fin.ext_iff]
    simp only [eq,if_neg (show 3*n^4+8*n^2+i.val ≠ 4*n^4+k e*n^2+pos k e by omega),
      if_neg (show 3*n^4+8*n^2+i.val ≠ 2*n^4+k e by omega)]
    exact mark_next (old.2.2.2.1 i)
  · intro f hf hit
    have kf := keys f
    have nf := num_lt k r f
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hf) with d|d
    · have lt : num k r (stamp f) < num k r (stamp e) := total_strict hit d
      have no : ¬ (e ∈ hits k r ∧ 2*n^4+4*n^3+k f=2*n^4+4*n^3+k e) := by
        rintro ⟨he,h⟩
        have := same_hits hit he (Nat.add_left_cancel h)
        exact (ne_of_lt d) (congrArg stamp this)
      obtain ⟨u,v,w⟩ := old.2.2.2.2 f d hit
      refine ⟨?_,?_,?_⟩ <;> rw [mem] <;> simp only [newMem] <;>
        rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
          if_neg (by omega),if_neg (by omega)] <;> assumption
    · have eq := stamp_inj d
      subst f
      simp only [mem,newMem,hit,true_and]
      refine ⟨?_,?_,?_⟩
      · rw [if_neg (by omega),if_neg (by omega),if_true]
      · rw [if_neg (by omega),if_true]
      · rw [if_true]

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchCode
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n m q j : ℕ} {s y z : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
def Keep (s z : Data) (m : ℕ) := ∀ j, (j < 2 ∨ j=9 ∨ m<j) → j ≠ 35 → z.reg j=s.reg j

theorem Keep.base (u : Keep s z m) (b : Base n s) : Base n z :=
  ⟨(u _ (Or.inl (by decide)) (by decide)).trans b.1,
   (u _ (Or.inl (by decide)) (by decide)).trans b.2.1,
   (u _ (Or.inr (.inl rfl)) (by decide)).trans b.2.2⟩

theorem Keep.trans (u : Keep s y m) (v : Keep y z m) : Keep s z m :=
  fun j h d => (v j h d).trans (u j h d)

theorem Keep.weaken (u : Keep s z m) (le : m ≤ j) : Keep s z j :=
  fun a h => u a (by omega)

structure Ptr (n : ℕ) (s : Data) : Prop where
  cnt : s.reg 25=2*n^4
  key : s.reg 26=3*n^4
  endT : s.reg 27=3*n^4+4*n^2
  occ : s.reg 28=4*n^4
  sq : s.reg 29=n^2
  rev : s.reg 30=2*n^4+4*n^3
  mark : s.reg 31=3*n^4+8*n^2

theorem Ptr.stays (p : Ptr n s) (u : Keep s z 20) : Ptr n z := by
  obtain ⟨a,b,c,d,e,f,g⟩ := p
  constructor <;> rw [u _ (by decide) (by decide)] <;> assumption

structure Row (s : Data) (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (i : Fin M) : Prop where
  p : s.reg 16=(indexCell n (P i)).val
  qid : s.reg 17=(indexCell n (Q i)).val
  tagId : s.reg 18=(tag i).val
  idx : s.reg 19=i.val

theorem Row.stays {i : Fin M} (p : Row s tag P Q i) (u : Keep s z 15) : Row z tag P Q i := by
  obtain ⟨a,b,c,d⟩ := p
  constructor <;> rw [u _ (by decide) (by decide)] <;> assumption

def incOps : List Prim :=
  [.bin 4 .add 25 2,.load 5 4,.bin 6 .add 5 1,.store 4 6,
   .bin 7 .mul 5 5,.bin 8 .mul 6 6,
   .bin 10 .mul 2 29,.bin 10 .add 28 10,.bin 10 .add 10 5,.store 10 19,
   .bin 11 .add 31 19]

def logOps : List Prim :=
  [.bin 12 .add 26 35,.store 12 2,.bin 12 .add 27 35,.store 12 19,
   .bin 35 .add 35 1,.bin 12 .add 30 2,.store 12 35]

def emit := Cmd.ifLE 0 8 (.seq (.store 11 3) (.ifLE 0 7 .skip (straight logOps))) .skip

def one (b c : Bool) := Cmd.seq (straight (keyOps b c)) (.seq (straight incOps) emit)

theorem coord {B : ℕ} (fn : n<B) (x : IndexPair n) (b : Bool) :
    ((if b then Op.div else Op.rem).eval B (indexCell n x).val n)%B =
      (pairCoord b x).val := by
  cases b
  · simp only [Bool.false_eq_true,if_false,Op.eval,indexCell_rem,pairCoord,
      Nat.mod_eq_of_lt (x.2.isLt.trans fn)]
  · simp only [if_true,Op.eval,indexCell_div,pairCoord,Nat.mod_eq_of_lt (x.1.isLt.trans fn)]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem make_key (hn : 30 ≤ n) (space : n^6 < radix A n) (hq : q ≤ n)
    (base : Base n s) (e : Event M) (row : Row s tag P Q e.1) :
    ∃ z, Exec A X Y tape (straight (keyOps e.2.1 e.2.2)) s 10 z ∧ Stable s z 15 ∧ z.mem=s.mem ∧
      z.reg 2 = key tag P Q e ∧ z.reg 3 = 1+side e.2.1 e.2.2 := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h := side_lt e.2.1 e.2.2
  have p := (pairCoord e.2.1 (P e.1)).isLt
  have u := (pairCoord e.2.2 (Q e.1)).isLt
  have t := (tag e.1).isLt.trans_le hq
  have h1 := pack_lt h t
  have h2 := pack_lt h1 p
  have h3 := pack_lt h2 u
  rw [show 4*n*n*n=4*n^3 by ring] at h3
  rw [show 4*n*n=4*n^2 by ring] at h2
  have w : n < radix A n := by omega
  have w0 : side e.2.1 e.2.2 < radix A n := by omega
  have w1 : 1+side e.2.1 e.2.2 < radix A n := by omega
  have w2 : side e.2.1 e.2.2*n < radix A n := by omega
  have w3 : side e.2.1 e.2.2*n+(tag e.1).val < radix A n := by omega
  have w4 : (side e.2.1 e.2.2*n+(tag e.1).val)*n < radix A n := by omega
  have w5 : (side e.2.1 e.2.2*n+(tag e.1).val)*n+(pairCoord e.2.1 (P e.1)).val < radix A n := by omega
  have w6 : ((side e.2.1 e.2.2*n+(tag e.1).val)*n+(pairCoord e.2.1 (P e.1)).val)*n < radix A n := by omega
  have w7 := h3.trans (show 4*n^3 < radix A n by omega)
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [keyOps,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,if_false]
  simp (config:={decide:=true}) only [keyOps,calculate,Prim.eval,Data.write,
    show ∀ x y, Op.add.eval (radix A n) x y = x+y from fun _ _ => rfl,
    show ∀ x y, Op.mul.eval (radix A n) x y = x*y from fun _ _ => rfl,
    if_true,if_false,row.p,row.qid,row.tagId,base.1,base.2.1,coord w,key,code,
    Nat.mod_eq_of_lt w0,Nat.mod_eq_of_lt w1,Nat.mod_eq_of_lt w2,Nat.mod_eq_of_lt w3,
    Nat.mod_eq_of_lt w4,Nat.mod_eq_of_lt w5,Nat.mod_eq_of_lt w6,Nat.mod_eq_of_lt w7,and_self]

variable {k : Event M → ℕ}
private theorem inc (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (base : Base n s) (ptr : Ptr n s) (e : Event M) (ke : k e < 4*n^3) (pe : pos k e < M)
    (id : s.reg 2=k e) (idx : s.reg 19=e.1.val) (cur : s.mem (2*n^4+k e) = pos k e) :
    ∃ z, Exec A X Y tape (straight incOps) s 11 z ∧ Stable s z 15 ∧ z.reg 2=k e ∧
      z.reg 3=s.reg 3 ∧ z.reg 7=(pos k e)^2 ∧ z.reg 8=(pos k e+1)^2 ∧
      z.reg 11=3*n^4+8*n^2+e.1.val ∧ ∀ a, z.mem a=
        if a=4*n^4+k e*n^2+pos k e then e.1.val else
        if a=2*n^4+k e then pos k e+1 else s.mem a := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have oe := occ_lt ke (pe.trans_le hm)
  have sq : (pos k e + 1)^2 ≤ n^4 := by
    rw [show n^4=(n^2)^2 by ring]
    exact Nat.pow_le_pow_left (pe.trans_le hm) 2
  have old := (Nat.pow_le_pow_left (Nat.le_succ (pos k e)) 2).trans sq
  have h1 : 2*n^4+k e < radix A n := by omega
  have h2 : pos k e < radix A n := by omega
  have h3 : pos k e+1 < radix A n := by omega
  have h4 : (pos k e)^2 < radix A n := by omega
  have h5 : (pos k e+1)^2 < radix A n := by omega
  have h6 : k e*n^2 < radix A n := by omega
  have h7 : 4*n^4+k e*n^2 < radix A n := by omega
  have h8 : 4*n^4+k e*n^2+pos k e < radix A n := by omega
  have h9 : 3*n^4+8*n^2+e.1.val < radix A n := by omega
  rw [pow_two] at h4 h5
  refine ⟨_,straight_exec A X Y incOps tape s,?_,id,rfl,?_⟩
  · intro j hj
    simp only [incOps,calculate,Prim.eval,Data.store,Data.write,show j≠4 by omega,show j≠5 by omega,
      show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,show j≠10 by omega,
      show j≠11 by omega,if_false]
  simp (config:={decide:=true}) only [incOps,calculate,Prim.eval,Data.store,Data.write,Op.eval,
    if_true,if_false,id,idx,ptr.cnt,ptr.occ,ptr.sq,ptr.mark,base.2.1,cur,
    Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
    Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,
    Nat.mod_eq_of_lt h9,pow_two (pos k e),pow_two (pos k e+1),true_and,implies_true]

private theorem do_log (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (base : Base n s) (ptr : Ptr n s) (e : Event M) (ke : k e < 4*n^3)
    (id : s.reg 2=k e) (idx : s.reg 19=e.1.val) (count : s.reg 35 < 4*M) :
    ∃ z, Exec A X Y tape (straight logOps) s 7 z ∧ Keep s z 15 ∧
      z.reg 35=s.reg 35+1 ∧ ∀ a, z.mem a=
        if a=2*n^4+4*n^3+k e then s.reg 35+1 else
        if a=3*n^4+4*n^2+s.reg 35 then e.1.val else
        if a=3*n^4+s.reg 35 then k e else s.mem a := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h1 : 3*n^4+s.reg 35 < radix A n := by omega
  have h2 : 3*n^4+4*n^2+s.reg 35 < radix A n := by omega
  have h3 : s.reg 35+1 < radix A n := by omega
  have h4 : 2*n^4+4*n^3+k e < radix A n := by omega
  refine ⟨_,straight_exec A X Y logOps tape s,?_,?_⟩
  · intro j hj hj'
    simp only [logOps,calculate,Prim.eval,Data.store,Data.write,show j≠12 by omega,hj',if_false]
  simp (config:={decide:=true}) only [logOps,calculate,Prim.eval,Data.store,Data.write,Op.eval,
    if_true,if_false,id,idx,ptr.key,ptr.endT,ptr.rev,base.2.1,
    Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
    true_and,implies_true]

theorem crossed (hn : 0<n) (x : ℕ) : n ≤ x^2 ↔ lightR n ≤ x := by
  obtain ⟨a,b,_⟩ := lightR_range hn
  constructor
  · intro h
    by_contra! d
    have := Nat.pow_le_pow_left (show x ≤ lightR n-1 by omega) 2
    omega
  · exact fun h => a.trans (Nat.pow_le_pow_left h _)

private theorem emit_run (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (base : Base n y) (ptr : Ptr n y) (e : Event M) (ke : k e < 4*n^3)
    (id : y.reg 2=k e) (idx : y.reg 19=e.1.val) (count : y.reg 35=num k (lightR n) (stamp e))
    (r3 : y.reg 3=1+side e.2.1 e.2.2) (r7 : y.reg 7=(pos k e)^2)
    (r8 : y.reg 8=(pos k e+1)^2) (r11 : y.reg 11=3*n^4+8*n^2+e.1.val)
    (cur : ∀ a, y.mem a=if a=4*n^4+k e*n^2+pos k e then e.1.val else
        if a=2*n^4+k e then pos k e+1 else s.mem a) :
    ∃ u ≤ 12, ∃ z, Exec A X Y tape emit y u z ∧ Keep y z 15 ∧
      z.reg 35=num k (lightR n) (stamp e+1) ∧ ∀ a, z.mem a=newMem n s k (lightR n) e a := by
  let r := lightR n
  have test8 : y.reg 0 ≤ y.reg 8 ↔ r ≤ pos k e+1 := by rw [base.1,r8,crossed (by omega)]
  have test7 : y.reg 0 ≤ y.reg 7 ↔ r ≤ pos k e := by rw [base.1,r7,crossed (by omega)]
  have nxt : num k r (stamp e+1)=y.reg 35 + if e ∈ hits k r then 1 else 0 := by
    rw [count]; exact total_next _ _
  by_cases hi : lightR n ≤ pos k e+1
  · have tr := test8.mpr hi
    let v := y.store 11 3
    have mark (a) : v.mem a=if a=3*n^4+8*n^2+e.1.val then 1+side e.2.1 e.2.2 else y.mem a := by
      simp only [v,Data.store,r3,r11]
    by_cases old : lightR n ≤ pos k e
    · have no : e ∉ hits k (lightR n) := fun h => by have := mem_hits.mp h; omega
      have exec : Exec A X Y tape emit y (1+(1+(1+0))) v :=
        .ifTrue tr (.seq (.prim (.store 11 3)) (.ifTrue (test7.mpr old) .skip))
      refine ⟨_,by decide,v,exec,fun _ _ _ => rfl,?_,?_⟩
      · rw [nxt,if_neg no,add_zero]; rfl
      intro a; simp only [newMem,no,hi,mark,cur,false_and,true_and,if_false]
    have yes : e ∈ hits k (lightR n) := mem_hits.mpr (by omega)
    obtain ⟨z,ez,sz,r35,mz⟩ := do_log A X Y (dropTape (dropTape (dropTape tape 1) 1) 1)
      (s:=v) hn space hm base (ptr.stays (z:=v) (fun _ _ _ => rfl)) e ke id idx (show y.reg 35<4*M by rw [count];exact num_lt _ _ _)
    have exec : Exec A X Y tape emit y (1+(1+(1+7+1))) z :=
      .ifTrue tr (.seq (.prim (.store 11 3)) (.ifFalse (mt test7.mp old) ez))
    refine ⟨_,by decide,z,exec,sz,?_,?_⟩
    · rw [nxt,if_pos yes]; exact r35
    intro a
    have eq : v.reg 35=num k (lightR n) (stamp e) := count
    simp only [newMem,yes,hi,mz,eq,mark,cur,true_and]
  have no : e ∉ hits k (lightR n) := fun h => by have := mem_hits.mp h; omega
  have exec : Exec A X Y tape emit y (1+0+1) y := .ifFalse (mt test8.mp hi) .skip
  refine ⟨_,by decide,y,exec,fun _ _ _ => rfl,?_,?_⟩
  · rw [nxt,if_neg no,add_zero]
  intro a; simp only [newMem,no,hi,cur,false_and,if_false]

theorem one_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2) (hq : q ≤ n)
    (base : Base n s) (ptr : Ptr n s) (e : Event M) (row : Row s tag P Q e.1)
    (old : Stored n s (key tag P Q) (lightR n) (stamp e)) :
    ∃ u ≤ 33, ∃ z, Exec A X Y tape (one e.2.1 e.2.2) s u z ∧ Keep s z 15 ∧
      Frame s z (2*n^4) (2*n^4+4*n^5) ∧ Stored n z (key tag P Q) (lightR n) (stamp e+1) := by
  obtain ⟨v,ev,sv,mv,id,r3⟩ := make_key A X Y tape hn space hq base e row
  have kv : Keep s v 15 := fun j h _ => sv j h
  have pv := ptr.stays (kv.weaken (by decide))
  have bv := kv.base base
  have ke := key_lt tag P Q hq e
  have cv : v.mem (2*n^4+key tag P Q e) = pos (key tag P Q) e := by
    rw [mv]; exact old.2.1 _ ke
  obtain ⟨y,ey,sy,id',sd,r7,r8,r11,my⟩ := inc A X Y (dropTape tape 10) hn space hm bv pv e ke
    (pos_lt hq e) id (row.stays kv).idx cv
  have ky : Keep v y 15 := fun j h _ => sy j h
  have keep := kv.trans ky
  have count := (sy 35 (by decide)).trans ((sv 35 (by decide)).trans old.1)
  rw [mv] at my
  obtain ⟨u,hu,z,ez,sz,cz,mz⟩ := emit_run A X Y (dropTape (dropTape tape 10) 11) hn space hm
    (keep.base base) (ptr.stays (keep.weaken (by decide))) e ke id' (row.stays keep).idx count
    (sd.trans r3) r7 r8 r11 my
  exact ⟨10+(11+u),by omega,z,.seq ev (.seq ey ez),keep.trans sz,
    stored_next hn hm (key_lt tag P Q hq) (pos_lt hq) e old cz mz⟩

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchFeed
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
structure Addr (n : ℕ) (s : Data) : Prop where
  xs : s.reg 21=n^3
  tags : s.reg 22=1+21*n^2
  dest : s.reg 23=1+2*n^2
  cells : s.reg 24=1+4*n^2

theorem Addr.stays (p : Addr n s) (u : Keep s z 20) : Addr n z := by
  obtain ⟨a,b,c,d⟩ := p
  constructor <;> rw [u _ (by decide) (by decide)] <;> assumption

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem setup_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (base : Base n s) :
    ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ Ptr n z ∧ Addr n z := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h0 : 1 < radix A n := by omega
  have h1 : 2 < radix A n := by omega
  have h2 : 3 < radix A n := by omega
  have h3 : 4 < radix A n := by omega
  have h4 : 8 < radix A n := by omega
  have h5 : 21 < radix A n := by omega
  have h6 : n^2 < radix A n := by omega
  have h7 : n^3 < radix A n := by omega
  have h8 : n^4 < radix A n := by omega
  have h9 : 21*n^2 < radix A n := by omega
  have h10 : 1+21*n^2 < radix A n := by omega
  have h11 : 2*n^2 < radix A n := by omega
  have h12 : 1+2*n^2 < radix A n := by omega
  have h13 : 4*n^2 < radix A n := by omega
  have h14 : 1+4*n^2 < radix A n := by omega
  have h15 : 2*n^4 < radix A n := by omega
  have h16 : 3*n^4 < radix A n := by omega
  have h17 : 4*n^4 < radix A n := by omega
  have h18 : 3*n^4+4*n^2 < radix A n := by omega
  have h19 : 4*n^3 < radix A n := by omega
  have h20 : 2*n^4+4*n^3 < radix A n := by omega
  have h21 : 8*n^2 < radix A n := by omega
  have h22 : 3*n^4+8*n^2 < radix A n := by omega
  have res : ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ z.reg 25=2*n^4 ∧ z.reg 26=3*n^4 ∧
      z.reg 27=3*n^4+4*n^2 ∧ z.reg 28=4*n^4 ∧ z.reg 29=n^2 ∧ z.reg 30=2*n^4+4*n^3 ∧
      z.reg 31=3*n^4+8*n^2 ∧ z.reg 21=n^3 ∧ z.reg 22=1+21*n^2 ∧ z.reg 23=1+2*n^2 ∧
      z.reg 24=1+4*n^2 := by
    refine ⟨_,straight_exec A X Y setupOps tape s,?_,rfl,?_⟩
    · intro j hj dj
      simp only [setupOps,calculate,Prim.eval,Data.write,dj,if_false,
        show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,show j≠20 by omega,show j≠21 by omega,
        show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,
        show j≠26 by omega,show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,
        show j≠30 by omega,show j≠31 by omega]
    simp (config:={decide:=true}) only [setupOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,Nat.zero_mod,show n*n=n^2 by ring,show n^2*n=n^3 by ring,show n^3*n=n^4 by ring,
      Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,
      Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,
      Nat.mod_eq_of_lt h12,Nat.mod_eq_of_lt h13,Nat.mod_eq_of_lt h14,Nat.mod_eq_of_lt h15,
      Nat.mod_eq_of_lt h16,Nat.mod_eq_of_lt h17,Nat.mod_eq_of_lt h18,Nat.mod_eq_of_lt h19,
      Nat.mod_eq_of_lt h20,Nat.mod_eq_of_lt h21,Nat.mod_eq_of_lt h22,
      and_self]
  obtain ⟨z,exec,keep,mem,r20,r35,p1,p2,p3,p4,p5,p6,p7,a1,a2,a3,a4⟩ := res
  exact ⟨z,exec,keep,mem,r20,r35,⟨p1,p2,p3,p4,p5,p6,p7⟩,⟨a1,a2,a3,a4⟩⟩

theorem transfer (hn : 30 ≤ n) (hm : M ≤ n^2) (src : Links s tag P Q)
    (fr : Frame s z (2*n^4) (2*n^4+4*n^5)) : Links z tag P Q := by
  obtain ⟨a,b,c,_⟩ := spaces hn
  have len := sampleLength_le (show 2 ≤ n by omega)
  intro i
  dsimp only
  obtain ⟨u,v,t,p,q⟩ := src i
  rw [fr _ (Or.inl (by omega)),fr (1+2*n^2+_) (Or.inl (by omega)),
    fr (1+21*n^2+_) (Or.inl (by omega)),fr (1+4*n^2+_) (Or.inl (by omega)),
    fr (1+4*n^2+_) (Or.inl (by omega))]
  exact ⟨u,v,t,p,q⟩

set_option maxHeartbeats 700000 in
theorem load_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (hq : matchingCount n ≤ n) (base : Base n s) (addr : Addr n s) (src : Links s tag P Q)
    (i : Fin M) (r20 : s.reg 20=1+i.val) :
    ∃ z, Exec A X Y tape (straight loadOps) s 12 z ∧ Stable s z 19 ∧
      z.mem=s.mem ∧ Row z tag P Q i := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have len := sampleLength_le (show 2 ≤ n by omega)
  let x := s.mem (n^3+i.val)
  let u := s.mem (1+2*n^2+x)
  obtain ⟨hx,hu,ht,hp,hq'⟩ := src i
  change x < sampleLength n at hx
  change u < sampleLength n at hu
  have tagb := (tag i).isLt.trans_le hq
  have h0 : n^2 < radix A n := by omega
  have h1 : n^3+i.val < radix A n := by omega
  have h2 : x < radix A n := by omega
  have h3 : 1+2*n^2+x < radix A n := by omega
  have h4 : u < radix A n := by omega
  have h5 : 1+21*n^2+x < radix A n := by omega
  have h6 : (tag i).val+1 < radix A n := by omega
  have h7 : 1+4*n^2+u < radix A n := by omega
  have h8 : 1+4*n^2+x < radix A n := by omega
  have h9 := (indexCell n (P i)).isLt.trans h0
  have h10 := (indexCell n (Q i)).isLt.trans h0
  have sub1 : (1+i.val+radix A n-1)%radix A n = i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have sub2 : ((tag i).val+1+radix A n-1)%radix A n = (tag i).val := by
    rw [show (tag i).val+1+radix A n-1=(tag i).val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  unfold u x at h4 h7
  unfold x at h2 h3 h5 h8
  refine ⟨_,straight_exec A X Y loadOps tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [loadOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega,
      show j≠16 by omega,show j≠17 by omega,show j≠18 by omega,show j≠19 by omega]
  have row : ∀ z : Data, z.reg 16=(indexCell n (P i)).val → z.reg 17=(indexCell n (Q i)).val →
      z.reg 18=(tag i).val → z.reg 19=i.val → Row z tag P Q i := fun _ => Row.mk
  apply row
  all_goals
    simp (config:={decide:=true}) only [loadOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r20,base.2.1,addr.xs,addr.dest,addr.tags,addr.cells,ht,hp,hq',sub1,sub2,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
      Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,
      Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10]

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchScan
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
def rowCode := Cmd.seq (straight loadOps)
  (.seq (one false false) (.seq (one false true) (.seq (one true false) (one true true))))

def scan := Cmd.seq (straight setupOps) (rangeLoop 20 34 1 rowCode)

set_option maxRecDepth 4000 in
theorem scan_safe : ClockSafe scan := by rfl

set_option maxRecDepth 4000 in
theorem scan_det : ClockDeterministic scan := by rfl

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem row_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (hq : matchingCount n ≤ n) (base : Base n s) (ptr : Ptr n s) (addr : Addr n s)
    (src : Links s tag P Q) (i : Fin M) (r20 : s.reg 20=1+i.val)
    (old : Stored n s (key tag P Q) (lightR n) (4*i.val)) :
    ∃ u ≤ 144, ∃ z, Exec A X Y tape rowCode s u z ∧ Keep s z 19 ∧
      Frame s z (2*n^4) (2*n^4+4*n^5) ∧
      Stored n z (key tag P Q) (lightR n) (4*(i.val+1)) := by
  obtain ⟨v,ev,sv,mv,row⟩ := load_correct A X Y tape hn space hm hq base addr src i r20
  have kv : Keep s v 19 := fun j h _ => sv j h
  have bv := kv.base base
  have pv := ptr.stays (kv.weaken (by decide))
  have start := stored_move old mv (sv 35 (by decide))
  let w := dropTape tape 12
  obtain ⟨ta,ca,a,ea,ka,ma,sa⟩ := one_correct A X Y w hn space hm hq bv pv (i,false,false) row start
  have step {u : Data} (k : Keep v u 15) :=
    And.intro (k.base bv) (And.intro (pv.stays (k.weaken (by decide))) (row.stays k))
  obtain ⟨ba,pa,ra⟩ := step ka
  obtain ⟨tb,cb,b,eb,kb,mb,sb⟩ := one_correct A X Y (dropTape w ta) hn space hm hq
    ba pa (i,false,true) ra sa
  have kab := ka.trans kb
  obtain ⟨bb,pb,rb⟩ := step kab
  obtain ⟨tc,cc,c,ec,kc,mc,sc⟩ := one_correct A X Y (dropTape (dropTape w ta) tb) hn space hm hq
    bb pb (i,true,false) rb sb
  have kabc := kab.trans kc
  obtain ⟨bc,pc,rc⟩ := step kabc
  obtain ⟨td,cd,d,ed,kd,md,sd⟩ := one_correct A X Y (dropTape (dropTape (dropTape w ta) tb) tc)
    hn space hm hq bc pc (i,true,true) rc sc
  refine ⟨12+(ta+(tb+(tc+td))),by omega,d,.seq ev (.seq ea (.seq eb (.seq ec ed))),
    kv.trans ((kabc.trans kd).weaken (by decide)),?_,?_⟩
  · intro j hj; rw [md _ hj,mc _ hj,mb _ hj,ma _ hj,mv]
  · rw [Nat.mul_succ]; exact sd

set_option maxHeartbeats 1200000 in
theorem scan_correct (hA : 6 ≤ A.factor) (hn : 30 ≤ n) (hm : M ≤ n^2)
    (hq : matchingCount n ≤ n) (base : Base n s) (len : s.reg 34=M)
    (src : Links s tag P Q) (fresh : ∀ j, 2*n^4 ≤ j → j < 4*n^4 → s.mem j=0) :
    ∃ u ≤ 1000*n^2, ∃ z, Exec A X Y tape scan s u z ∧ Base n z ∧
      (∀ j, 32≤j → j≠35 → z.reg j=s.reg j) ∧ Frame s z (2*n^4) (2*n^4+4*n^5) ∧
      ∃ K, ∃ B : Cross.Batches tag P Q (lightR n) K, Out z B := by
  have space : n^6 < radix A n := radix_power_lt A n (by omega)
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  obtain ⟨v,ev,kv,mv,r20,r35,ptr,addr⟩ := setup_correct A X Y tape hn space base
  let I (i : ℕ) (y : Data) := Keep v y 20 ∧ Frame s y (2*n^4) (2*n^4+4*n^5) ∧
    Stored n y (key tag P Q) (lightR n) (4*i)
  have init : I 0 v := ⟨fun _ _ _ => rfl,fun _ _ => congrFun mv _,
    stored_init hn r35 hm (by rw [mv];exact fresh)⟩
  have body (i : ℕ) (hi : i<M) (y : Data) (w : ℕ → Fin (radix A n))
      (idx : y.reg 20=1+i) (last : y.reg 34=1+M-1) (unit : y.reg 1=1) (inv : I i y) :
      ∃ t z, Exec A X Y w rowCode y t z ∧ 0≤t ∧ t≤144 ∧ z.reg 20=1+i ∧
        z.reg 34=1+M-1 ∧ z.reg 1=1 ∧ I (i+1) (z.write (radix A n) 20 (1+i+1)) := by
    obtain ⟨ky,my,old⟩ := inv
    obtain ⟨u,hu,z,ez,kz,mz,data⟩ := row_correct A X Y w hn space hm hq
      (ky.base (kv.base base)) (ptr.stays ky) (addr.stays ky) (transfer hn hm src my) ⟨i,hi⟩ idx old
    refine ⟨u,z,ez,Nat.zero_le _,hu,(kz _ (by decide) (by decide)).trans idx,
      (kz _ (by decide) (by decide)).trans last,(kz _ (by decide) (by decide)).trans unit,
      ?_,fun j h => (mz j h).trans (my j h),?_⟩
    · intro j hj dj
      simp only [Data.write,if_neg (show j≠20 by omega)]
      exact (ky.trans (kz.weaken (by decide))) _ hj dj
    · exact stored_move data rfl rfl
  have last := (kv 34 (by decide) (by decide)).trans len
  obtain ⟨t,z,ez,_,cost,_,_,_,keep,frame,data⟩ :=
    exec_range_bounds (cur:=20) (last:=34) (one:=1) (base:=1) (m:=M)
      A X Y (dropTape tape 25) v rowCode I (fun _ => 0) (fun _ => 144)
      (by decide) (by decide) (by omega) (by omega) r20 (by omega) (kv.base base).2.1 init body
  rw [rangeCost_const] at cost
  have ks := kv.trans (keep.weaken (by decide))
  exact ⟨25+t,by omega,z,.seq ev ez,ks.base base,fun j h => ks j (by omega),frame,read_batches hq data⟩

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchFixed
section
namespace XYSort.RAM.Gap.Batch
open Finset Cross
variable {M n q r t K : ℕ} {z u : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
theorem Mark.unique {k : Event M → ℕ} {i : Fin M} {d e : ℕ}
    (a : Mark k r t i d) (b : Mark k r t i e) : d=e := by
  rcases a with ⟨rfl,ha⟩|⟨x,y,rfl,ax,ay,amax⟩ <;>
    rcases b with ⟨rfl,hb⟩|⟨l,h,rfl,bx,by',bmax⟩
  · rfl
  · exact False.elim (by have := ha l h bx; omega)
  · exact False.elim (by have := hb x y ax; omega)
  · have he := stamp_inj (le_antisymm (bmax x y ax ay) (amax l h bx by'))
    cases he
    rfl

variable [NeZero r] {B D : Batches tag P Q r K}
theorem Out.ext (a : Out z B) (b : Out u D) : B=D := by
  let k := key tag P Q
  have log (j : Fin K) :
      ((B.endTime j,B.b j,B.c j) : Event M) = (D.endTime j,D.b j,D.c j) :=
    total_unique (a.orderLog j).1 (b.orderLog j).1
      ((a.orderLog j).2.1.trans (b.orderLog j).2.1.symm)
  have times : B.endTime = D.endTime := funext fun i => congrArg Prod.fst (log i)
  have left : B.b=D.b := funext fun i => congrArg (fun e : Event M => e.2.1) (log i)
  have right : B.c=D.c := funext fun i => congrArg (fun e : Event M => e.2.2) (log i)
  have occ : B.occ=D.occ := by
    funext j i
    obtain ⟨v,hv,kv,pv⟩ := (a.orderLog j).2.2 i
    obtain ⟨w,hw,kw,pw⟩ := (b.orderLog j).2.2 i
    have eq : k v=k w := kv.trans ((congrArg k (log j)).trans kw.symm)
    have rank : total (bucket k (k w)) (stamp v) = total (bucket k (k w)) (stamp w) := by
      rw [← eq]
      exact pv.trans ((show pos k w=i.val from pw).symm.trans
        (by unfold pos;rw [eq]))
    have vw := total_unique (mem_bucket.mpr eq) (mem_bucket.mpr rfl) rank
    rw [← hv,← hw,vw]
  cases B
  cases D
  simp only at times left right occ
  subst_vars
  rfl

theorem Out.marks (a : Out z B) (b : Out u D) (i : Fin M) :
    z.mem (3*n^4+8*n^2+i.val)=u.mem (3*n^4+8*n^2+i.val) :=
  (a.latest i).unique (b.latest i)

end XYSort.RAM.Gap.Batch
end

-- Solutions.ChosenBatch
section
namespace XYSort.RAM.Gap.Propose
open Cross Signed MS
variable {M n K : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} [NeZero (lightR n)]
  {B : Batches tag P Q (lightR n) K}
theorem Locked.unique {D F : HeavyData n M K} (h : Locked B D) (k : Locked B F) : D=F := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨k,rfl⟩ := k
  rfl

theorem Locked.chosen {D : HeavyData n M K} (h : Locked B D) : Chosen B D := by
  obtain ⟨p,rfl⟩ := h
  exact (Classical.choose_spec p).2.1

theorem lock_of_marks (B : Batches tag P Q (lightR n) K)
    (h : Batch.Out s B) (hp : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hq : ∀ i j, tag i = tag j → Q i = Q j → i = j) :
    ∃ D : HeavyData n M K, HeavyOK tag P Q (lightR n) D ∧ Hints s tag P Q D ∧ Locked B D := by
  have e : ∃ D, Shared B D := by
    obtain ⟨D,ok,hints,chosen⟩ := data_of_marks B h hp hq
    refine ⟨D,ok,chosen,?_⟩
    intro y hy i
    rw [hy.marks h i]
    exact hints i
  have result := Classical.choose_spec e
  exact ⟨_,result.1,result.2.2 s h,e,rfl⟩

end XYSort.RAM.Gap.Propose
end

-- Solutions.MixedRoute
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n : ℕ} {p q : IndexPair n} {s : Data}
/-- Signed row/column references in the two current pairs. -/
abbrev Ref := Bool × Bool × Bool

def resolve (p q : IndexPair n) (v : Ref) : Vertex n :=
  (v.1,v.2.1,pairCoord (!v.2.1) (if v.2.2 then q else p))

def inv (v : Ref) : Ref := (!v.1,v.2)

def src (v : Ref) : ℕ := (if v.2.2 then 5 else 3) + if v.2.1 then 1 else 0

def delta (v : Ref) : ℕ := if v.1 then 29 else 9

def put (d : ℕ) (v : Ref) : Prim := .bin d .add (src v) (delta v)

def emit (u v w x : Ref) : List Prim :=
  [put 11 u,put 12 (inv v),put 13 v,put 14 (inv u),
   put 15 w,put 16 (inv x),put 17 x,put 18 (inv w)]

def Fields (s : Data) (p q : IndexPair n) :=
  s.reg 3=p.1.val ∧ s.reg 4=n+p.2.val ∧ s.reg 5=q.1.val ∧ s.reg 6=n+q.2.val ∧
  s.reg 9=0 ∧ s.reg 29=2*n

def Output (s : Data) (u v w x : Vertex n) :=
  s.reg 11=(enc n u).val ∧ s.reg 12=(enc n (opp v)).val ∧
  s.reg 13=(enc n v).val ∧ s.reg 14=(enc n (opp u)).val ∧
  s.reg 15=(enc n w).val ∧ s.reg 16=(enc n (opp x)).val ∧
  s.reg 17=(enc n x).val ∧ s.reg 18=(enc n (opp w)).val

theorem Fields.read (h : Fields s p q) (v : Ref) :
    s.reg (src v) + s.reg (delta v) = (enc n (resolve p q v)).val := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  rcases v with ⟨_|_,_|_,_|_⟩ <;> simp [src,delta,enc_val,resolve,pairCoord,a,b,c,d,e,f]

theorem src_ne {i : ℕ} (h : 11 ≤ i) (v : Ref) : src v ≠ i := by unfold src; split_ifs <;> omega

theorem delta_ne {i : ℕ} (h : 11 ≤ i) (l : i≤18) (v : Ref) : delta v ≠ i := by
  unfold delta; split <;> omega

def Pres (s z : Data) := (∀ j, j<11 ∨ 18<j → z.reg j=s.reg j) ∧ z.mem=s.mem

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1200000 in
theorem emit_run (h : Fields s p q) (lim : 4*n<radix A n) (u v w x : Ref) :
    ∃ z, Exec A X Y tape (straight (emit u v w x)) s 8 z ∧ Pres s z ∧
      Output z (resolve p q u) (resolve p q v) (resolve p q w) (resolve p q x) := by
  have fit (i : Ref) := (enc n (resolve p q i)).isLt.trans lim
  have eq (i : Ref) : resolve p q (inv i) = opp (resolve p q i) := by rfl
  refine ⟨_,straight_exec A X Y (emit u v w x) tape s,⟨?_,rfl⟩,?_⟩
  · intro j hj
    simp only [emit,put,calculate,Prim.eval,Data.write,show j≠11 by omega,
      show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,show j≠15 by omega,
      show j≠16 by omega,show j≠17 by omega,show j≠18 by omega,if_false]
  simp (config:={decide:=true}) only [Output,emit,put,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,src_ne (by decide : 11≤11),src_ne (by decide : 11≤12),
    src_ne (by decide : 11≤13),src_ne (by decide : 11≤14),src_ne (by decide : 11≤15),
    src_ne (by decide : 11≤16),src_ne (by decide : 11≤17),
    delta_ne (by decide : 11≤11) (by decide),delta_ne (by decide : 11≤12) (by decide),
    delta_ne (by decide : 11≤13) (by decide),delta_ne (by decide : 11≤14) (by decide),
    delta_ne (by decide : 11≤15) (by decide),delta_ne (by decide : 11≤16) (by decide),
    delta_ne (by decide : 11≤17) (by decide),h.read]
  simp only [Nat.mod_eq_of_lt (fit _)]
  all_goals simp [eq]

def branch (x y : ℕ) (yes no : Cmd) := Cmd.ifLE x y (.seq (.const 9 0) yes) no

theorem branch_run {x y d : ℕ} {yes no : Cmd} {z : Data} (hz : s.reg 9=0)
    (run : Exec A X Y (if s.reg x≤s.reg y then dropTape (dropTape tape 1) 1 else dropTape tape 1)
      (if s.reg x≤s.reg y then yes else no) s d z) :
    Exec A X Y tape (branch x y yes no) s (2+d) z := by
  split_ifs at run
  next h =>
    have c : Exec A X Y (dropTape tape 1) (.const 9 0) s 1 s := by
      have eq : s.write (radix A n) 9 0=s := by
        have he : (fun i => if i=9 then 0%radix A n else s.reg i) = s.reg := by
          funext i;by_cases hi : i=9 <;> simp [hi,hz]
        unfold Data.write;rw [he]
      have e : Exec A X Y (dropTape tape 1) (.const 9 0) s 1 (s.write (radix A n) 9 0) := .prim _
      rwa [eq] at e
    rw [show 2+d=1+(1+d) by omega]
    exact .ifTrue h (.seq c run)
  next h =>
    rw [show 2+d=1+d+1 by omega]
    exact .ifFalse h run

end XYSort.RAM.Gap.Propose
end

-- Solutions.MixedChoice
section
namespace XYSort.RAM.Gap.Propose
open Cross Signed MS
variable {n M K : ℕ} {s : Data} {p q : IndexPair n}
def lightRef (a b : Bool) : Ref × Ref × Ref × Ref :=
  ((true,false,true), (if a then (true,true,true) else (false,false,true)),
    (false,false,false), (if b then (false,true,false) else (true,false,false)))

def heavyRef (a b : Bool) : Ref × Ref × Ref × Ref :=
  ((false,!a,false),(true,!b,true),(false,a,false),(true,b,true))

abbrev Four := Ref × Ref × Ref × Ref

def writeFour (d : Four) := straight (emit d.1 d.2.1 d.2.2.1 d.2.2.2)

def choosePair (i j k l : ℕ) (f : Bool → Bool → Four) :=
  branch i j (branch 7 k (writeFour (f false false)) (writeFour (f false true)))
    (branch 7 l (writeFour (f true false)) (writeFour (f true true)))

def lightPair :=
  branch 8 9 (branch 10 9 (writeFour (lightRef false false)) (writeFour (lightRef false true)))
    (branch 10 9 (writeFour (lightRef true false)) (writeFour (lightRef true true)))

def route := branch 7 9 lightPair (choosePair 7 30 1 31 heavyRef)

def decision (s : Data) : Four :=
  if s.reg 7 ≤ s.reg 9 then lightRef (decide (s.reg 9 < s.reg 8)) (decide (s.reg 9 < s.reg 10))
  else if s.reg 7 ≤ s.reg 30 then heavyRef false (decide (s.reg 1 < s.reg 7))
  else heavyRef true (decide (s.reg 31 < s.reg 7))

def Render (p q : IndexPair n) (z : Data) (d : Four) :=
  Output z (resolve p q d.1) (resolve p q d.2.1) (resolve p q d.2.2.1) (resolve p q d.2.2.2)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem branch_ex {x y cost : ℕ} {yes no : Cmd} {post : Data → Prop} (hz : s.reg 9=0)
    (h : ∃ z, Exec A X Y (if s.reg x≤s.reg y then dropTape (dropTape tape 1) 1 else dropTape tape 1)
      (if s.reg x≤s.reg y then yes else no) s cost z ∧ post z) :
    ∃ z, Exec A X Y tape (branch x y yes no) s (2+cost) z ∧ post z := by
  obtain ⟨z,e,k⟩ := h
  exact ⟨z,branch_run A X Y tape hz e,k⟩

theorem route_run (h : Fields s p q) (lim : 4*n<radix A n) :
    ∃ z, Exec A X Y tape route s 14 z ∧ Pres s z ∧ Render p q z (decision s) := by
  have hz := h.2.2.2.2.1
  unfold route lightPair choosePair decision
  apply branch_ex (cost:=12) A X Y tape hz
  split
  all_goals
    apply branch_ex (cost:=10) A X Y _ hz
    split
  all_goals
    apply branch_ex (cost:=8) A X Y _ hz
    split
  all_goals
    simp_all only [Nat.not_le,decide_eq_true,
      decide_eq_false,not_lt]
  all_goals exact emit_run A X Y _ h lim _ _ _ _

variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {D : HeavyData n M K} {T : RoundTape n}
def Control (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (i : Fin M) :=
  ((LightAt tag P Q (lightR n) i ∧ s.reg 7=0) ∨
    (¬ LightAt tag P Q (lightR n) i ∧ s.reg 7=1+Batch.side (D.b i) (D.c i))) ∧
  (s.reg 8≠0 ↔ ∃ t, fires P T t i) ∧ (s.reg 10≠0 ↔ ∃ t, fires Q T t i)

theorem decision_result {z : Data} {i : Fin M} (base : Base n s)
    (a : s.reg 30=2) (b : s.reg 31=3) (ctrl : Control s tag P Q D T i)
    (out : Render (P i) (Q i) z (decision s)) :
    let f := proposals tag P Q D T i
    Output z (f false).u (f false).v (f true).u (f true).v := by
  obtain ⟨h,fireP,fireQ⟩ := ctrl
  rcases h with ⟨light,d⟩ | ⟨heavy',d⟩
  · simp only [decision,d,base.2.2,le_refl,if_true,Nat.pos_iff_ne_zero,fireP,fireQ] at out
    by_cases p : ∃ t, fires P T t i <;> by_cases q : ∃ t, fires Q T t i <;>
      simp [base.2.2,Nat.pos_iff_ne_zero,fireP,fireQ,proposals,light,request,p,q,Render,lightRef,resolve,pairCoord,loop,opp] at out ⊢ <;>
      exact out
  · simp only [decision,d,base.2.2,base.2.1,a,b] at out
    simp only [proposals,if_neg heavy',heavy,term]
    cases hb : D.b i <;> cases hc : D.c i <;>
      simp [hb,hc,Batch.side,Render,heavyRef,resolve,pairCoord] at out ⊢ <;> exact out

end XYSort.RAM.Gap.Propose
end

-- Solutions.MixedFetch
section
namespace XYSort.RAM.Gap.Propose
open Cross MS
variable {n M K : ℕ} {s z : Data} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {T : RoundTape n}
def Room (n R : ℕ) := 30≤n ∧ n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 30*n^5<R

theorem room (A : Program) (ha : 6 ≤ A.factor) (hn : 30 ≤ n) : Room n (radix A n) := by
  have grow (j : ℕ) : 30*n^j ≤ n^(j+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  have h := grow 1
  rw [pow_one] at h
  change 30*n ≤ n^2 at h
  exact ⟨hn,by omega,grow 2,grow 3,grow 4,(grow 5).trans_lt (radix_power_lt A n (by omega))⟩

structure Regs (n : ℕ) (s : Data) : Prop where
  base : Base n s
  r22 : s.reg 22=n^3
  r23 : s.reg 23=1+2*n^2
  r24 : s.reg 24=1+4*n^2
  r25 : s.reg 25=n^3+2*n^2
  r26 : s.reg 26=n^3+3*n^2
  r27 : s.reg 27=3*n^4+8*n^2
  r28 : s.reg 28=10*n^5
  r29 : s.reg 29=2*n
  r30 : s.reg 30=2
  r31 : s.reg 31=3

theorem Regs.move (r : Regs n s) (h : Stable s z 21) : Regs n z :=
  ⟨⟨(h _ (by decide)).trans r.base.1,(h _ (by decide)).trans r.base.2.1,(h _ (by decide)).trans r.base.2.2⟩,
    (h _ (by decide)).trans r.r22,(h _ (by decide)).trans r.r23,(h _ (by decide)).trans r.r24,
    (h _ (by decide)).trans r.r25,(h _ (by decide)).trans r.r26,(h _ (by decide)).trans r.r27,
    (h _ (by decide)).trans r.r28,(h _ (by decide)).trans r.r29,(h _ (by decide)).trans r.r30,
    (h _ (by decide)).trans r.r31⟩

def setup : List Prim :=
  [.const 30 2,.const 31 3,.bin 29 .mul 30 0,
   .bin 3 .mul 0 0,.bin 22 .mul 3 0,.bin 4 .mul 22 0,.bin 5 .mul 4 0,
   .const 6 10,.bin 28 .mul 6 5,
   .bin 7 .mul 30 3,.bin 23 .add 1 7,.bin 25 .add 22 7,
   .bin 7 .mul 31 3,.bin 26 .add 22 7,
   .const 7 4,.bin 7 .mul 7 3,.bin 24 .add 1 7,
   .bin 7 .add 7 7,.bin 4 .mul 31 4,.bin 27 .add 4 7]

def fetch : List Prim :=
  [.bin 3 .add 22 2,.load 3 3,.bin 4 .add 23 3,.load 4 4,
   .bin 3 .add 24 3,.load 6 3,.bin 4 .add 24 4,.load 4 4,
   .bin 3 .div 4 0,.bin 4 .rem 4 0,.bin 4 .add 0 4,
   .bin 5 .div 6 0,.bin 6 .rem 6 0,.bin 6 .add 0 6,
   .bin 7 .add 27 2,.load 7 7,.bin 8 .add 25 2,.load 8 8,.bin 10 .add 26 2,.load 10 10]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1700000 in
theorem setup_run (base : Base n s) (room' : Room n (radix A n)) :
    ∃ z, Exec A X Y tape (straight setup) s 20 z ∧ Stable s z 31 ∧ z.mem=s.mem ∧ Regs n z := by
  obtain ⟨a,b,c,d,e,f⟩ := room'
  have fit0 : 2 < radix A n := by omega
  have fit1 : 3 < radix A n := by omega
  have fit2 : 2*n < radix A n := by omega
  have fit3 : n^2 < radix A n := by omega
  have fit4 : n^3 < radix A n := by omega
  have fit5 : n^4 < radix A n := by omega
  have fit6 : n^5 < radix A n := by omega
  have fit7 : 10 < radix A n := by omega
  have fit8 : 10*n^5 < radix A n := by omega
  have fit9 : 2*n^2 < radix A n := by omega
  have fit10 : 1+2*n^2 < radix A n := by omega
  have fit11 : n^3+2*n^2 < radix A n := by omega
  have fit12 : 3*n^2 < radix A n := by omega
  have fit13 : n^3+3*n^2 < radix A n := by omega
  have fit14 : 4 < radix A n := by omega
  have fit15 : 4*n^2 < radix A n := by omega
  have fit16 : 1+4*n^2 < radix A n := by omega
  have fit17 : 4*n^2+4*n^2 < radix A n := by omega
  have fit18 : 3*n^4 < radix A n := by omega
  have fit19 : 3*n^4+(4*n^2+4*n^2) < radix A n := by omega
  refine ⟨_,straight_exec A X Y setup tape s,?_,rfl,base,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp only [setup,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,show j≠26 by omega,
      show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,show j≠30 by omega,show j≠31 by omega,if_false]
  all_goals
    simp (config:={decide:=true}) only [setup,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,←sq,show n^2*n=n^3 by ring,show n^3*n=n^4 by ring,
      show n^4*n=n^5 by ring,Nat.mod_eq_of_lt fit0,
      Nat.mod_eq_of_lt fit1,
      Nat.mod_eq_of_lt fit2,
      Nat.mod_eq_of_lt fit3,
      Nat.mod_eq_of_lt fit4,
      Nat.mod_eq_of_lt fit5,
      Nat.mod_eq_of_lt fit6,
      Nat.mod_eq_of_lt fit7,
      Nat.mod_eq_of_lt fit8,
      Nat.mod_eq_of_lt fit9,
      Nat.mod_eq_of_lt fit10,
      Nat.mod_eq_of_lt fit11,
      Nat.mod_eq_of_lt fit12,
      Nat.mod_eq_of_lt fit13,
      Nat.mod_eq_of_lt fit14,
      Nat.mod_eq_of_lt fit15,
      Nat.mod_eq_of_lt fit16,
      Nat.mod_eq_of_lt fit17,
      Nat.mod_eq_of_lt fit18,
      Nat.mod_eq_of_lt fit19] <;> omega

set_option maxHeartbeats 1900000 in
theorem fetch_run (r : Regs n s) (room' : Room n (radix A n)) (hm : M≤n^2)
    (i : Fin M) (idx : s.reg 2=i.val) (links : Links s tag P Q)
    (hints : Hints s tag P Q D) (bits : FireBits s P Q T)
    (fitsP : ∀ i : Fin M, s.mem (n^3+2*n^2+i.val) < radix A n)
    (fitsQ : ∀ i : Fin M, s.mem (n^3+3*n^2+i.val) < radix A n) :
    ∃ z, Exec A X Y tape (straight fetch) s 20 z ∧ Stable s z 21 ∧ z.reg 2=i.val ∧ z.mem=s.mem ∧
      Control z tag P Q D T i ∧ Fields z (P i) (Q i) := by
  obtain ⟨a,b,c,d,e,f⟩ := room'
  have hi := i.isLt
  have hl := sampleLength_le (by omega : 2≤n)
  obtain ⟨hs,hd,_,p,q⟩ := links i
  have ip := (indexCell n (P i)).isLt
  have iq := (indexCell n (Q i)).isLt
  have p1 := (P i).1.isLt
  have p2 := (P i).2.isLt
  have q1 := (Q i).1.isLt
  have q2 := (Q i).2.isLt
  have fb : s.mem (3*n^4+8*n^2+i.val) < radix A n := by
    have := Batch.side_lt (D.b i) (D.c i)
    rcases hints i with ⟨_,h⟩|⟨_,h⟩ <;> omega
  have fp := fitsP i
  have fq := fitsQ i
  have fit0 : n^3+2*n^2+i.val < radix A n := by omega
  have fit1 : n^3+3*n^2+i.val < radix A n := by omega
  have fit2 : 3*n^4+8*n^2+i.val < radix A n := by omega
  have fit3 : n^3+i.val < radix A n := by omega
  have fit4 : s.mem (n^3+i.val) < radix A n := by omega
  have fit5 : 1+2*n^2+s.mem (n^3+i.val) < radix A n := by omega
  have fit6 : s.mem (1+2*n^2+s.mem (n^3+i.val)) < radix A n := by omega
  have fit7 : 1+4*n^2+s.mem (n^3+i.val) < radix A n := by omega
  have fit8 : 1+4*n^2+s.mem (1+2*n^2+s.mem (n^3+i.val)) < radix A n := by omega
  have fit9 : (indexCell n (P i)).val < radix A n := by omega
  have fit10 : (indexCell n (Q i)).val < radix A n := by omega
  have fit11 : (P i).1.val < radix A n := by omega
  have fit12 : (P i).2.val < radix A n := by omega
  have fit13 : (Q i).1.val < radix A n := by omega
  have fit14 : (Q i).2.val < radix A n := by omega
  have fit15 : n+(P i).2.val < radix A n := by omega
  have fit16 : n+(Q i).2.val < radix A n := by omega
  refine ⟨_,straight_exec A X Y fetch tape s,?_,idx,rfl,?_,?_⟩
  · intro j hj
    simp only [fetch,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,show j≠10 by omega,if_false]
  · simp (config:={decide:=true}) only [Control,fetch,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,idx,r.r25,r.r26,r.r27,Nat.mod_eq_of_lt fit0,
      Nat.mod_eq_of_lt fit1,
      Nat.mod_eq_of_lt fit2,
      Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt fp,Nat.mod_eq_of_lt fq]
    exact ⟨hints i,bits.1 i,bits.2 i⟩
  · simp (config:={decide:=true}) only [Fields,fetch,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,idx,r.base.1,r.base.2.2,r.r22,r.r23,r.r24,r.r29,p,q,indexCell_div,indexCell_rem,
      Nat.mod_eq_of_lt fit3,
      Nat.mod_eq_of_lt fit4,
      Nat.mod_eq_of_lt fit5,
      Nat.mod_eq_of_lt fit6,
      Nat.mod_eq_of_lt fit7,
      Nat.mod_eq_of_lt fit8,
      Nat.mod_eq_of_lt fit9,
      Nat.mod_eq_of_lt fit10,
      Nat.mod_eq_of_lt fit11,
      Nat.mod_eq_of_lt fit12,
      Nat.mod_eq_of_lt fit13,
      Nat.mod_eq_of_lt fit14,
      Nat.mod_eq_of_lt fit15,
      Nat.mod_eq_of_lt fit16,and_self]

end XYSort.RAM.Gap.Propose
end

-- Solutions.MixedWrite
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n i M : ℕ} {s z : Data} {u v w x : Vertex n}
def writeOps : List Prim :=
  [.const 8 8,.bin 8 .mul 8 2,.bin 8 .add 28 8,
    .store 8 11,.bin 8 .add 8 1,.store 8 12,.bin 8 .add 8 1,
    .store 8 13,.bin 8 .add 8 1,.store 8 14,.bin 8 .add 8 1,
    .store 8 15,.bin 8 .add 8 1,.store 8 16,.bin 8 .add 8 1,
    .store 8 17,.bin 8 .add 8 1,.store 8 18]

def WordsAt (s : Data) (a : ℕ) (u v w x : Vertex n) :=
  s.mem a=(enc n u).val ∧ s.mem (a+1)=(enc n (opp v)).val ∧
  s.mem (a+2)=(enc n v).val ∧ s.mem (a+3)=(enc n (opp u)).val ∧
  s.mem (a+4)=(enc n w).val ∧ s.mem (a+5)=(enc n (opp x)).val ∧
  s.mem (a+6)=(enc n x).val ∧ s.mem (a+7)=(enc n (opp w)).val

def dest (n i : ℕ) := 10*n^5+8*i

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1200000 in
theorem write_run (out : Output s u v w x) (r1 : s.reg 1=1) (idx : s.reg 2=i)
    (ptr : s.reg 28=10*n^5) (space : dest n i+8<radix A n) :
    ∃ z, Exec A X Y tape (straight writeOps) s 18 z ∧ Stable s z 21 ∧ z.reg 2=i ∧
      Frame s z (dest n i) 8 ∧ WordsAt z (dest n i) u v w x := by
  have eq : 10*n^5+8*i=dest n i := rfl
  have fit : 8 < radix A n := by omega
  have mul : 8*i < radix A n := by omega
  have a0 : dest n i < radix A n := by omega
  have a1 : dest n i+1 < radix A n := by omega
  have a2 : dest n i+2 < radix A n := by omega
  have a3 : dest n i+3 < radix A n := by omega
  have a4 : dest n i+4 < radix A n := by omega
  have a5 : dest n i+5 < radix A n := by omega
  have a6 : dest n i+6 < radix A n := by omega
  have a7 : dest n i+7 < radix A n := by omega
  let z := calculate A X Y tape s writeOps
  have wr (j) : z.mem j =
      if j=dest n i+7 then s.reg 18 else if j=dest n i+6 then s.reg 17 else
      if j=dest n i+5 then s.reg 16 else if j=dest n i+4 then s.reg 15 else
      if j=dest n i+3 then s.reg 14 else if j=dest n i+2 then s.reg 13 else
      if j=dest n i+1 then s.reg 12 else if j=dest n i then s.reg 11 else s.mem j := by
    simp (config:={decide:=true}) only [z,writeOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,r1,idx,ptr,eq,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt a0,
      Nat.mod_eq_of_lt a1,Nat.mod_eq_of_lt a2,Nat.mod_eq_of_lt a3,Nat.mod_eq_of_lt a4,
      Nat.mod_eq_of_lt a5,Nat.mod_eq_of_lt a6,Nat.mod_eq_of_lt a7]
  refine ⟨z,straight_exec A X Y writeOps tape s,?_,idx,?_,?_⟩
  · intro j hj
    simp only [z,writeOps,calculate,Prim.eval,Data.write,Data.store,show j≠8 by omega,if_false]
  · intro j hj;rw [wr];split_ifs <;> first | rfl | omega
  · simpa [WordsAt,wr,Output] using out

theorem words_pairs {I : Type} {p : Fin M → Bool → Proposal n I}
    (hn : 0<n) (j : Fin M)
    (h : WordsAt z (dest n j.val) (p j false).u (p j false).v (p j true).u (p j true).v)
    (k : ℕ) (lo : 4*j.val ≤ k) (hi : k < 4*j.val+4) :
    z.mem (10*n^5+2*k)=(enc n (left hn p k)).val ∧
    z.mem (10*n^5+2*k+1)=(enc n (right hn p k)).val := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := h
  have t := step_edge hn p j false
  have w := step_edge hn p j true
  simp only [Bool.false_eq_true,ite_false,ite_true,add_zero] at t w
  rcases t with ⟨u₀,v₀,u₁,v₁⟩
  rcases w with ⟨u₂,v₂,u₃,v₃⟩
  unfold dest at *
  have : k=4*j.val ∨ k=4*j.val+1 ∨ k=4*j.val+2 ∨ k=4*j.val+2+1 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · rw [u₀,v₀,show 10*n^5+2*(4*j.val)=10*n^5+8*j.val by omega];exact ⟨a,b⟩
  · rw [u₁,v₁,show 10*n^5+2*(4*j.val+1)=10*n^5+8*j.val+2 by omega];exact ⟨c,d⟩
  · rw [u₂,v₂,show 10*n^5+2*(4*j.val+2)=10*n^5+8*j.val+4 by omega];exact ⟨e,f⟩
  · rw [u₃,v₃,show 10*n^5+2*(4*j.val+2+1)=10*n^5+8*j.val+6 by omega];exact ⟨g,h⟩

end XYSort.RAM.Gap.Propose
end

-- Solutions.MixedPair
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M K : ℕ} {s z : Data} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {T : RoundTape n}
def pairOp := Cmd.seq (straight fetch) (.seq route (straight writeOps))

def generate := Cmd.seq (straight setup) (Count.descend 34 pairOp)

theorem Ready.move {R : ℕ} (h : Ready s tag P Q D T)
    (hr : Room n R) (hm : M≤n^2) (eq : ∀ j < 10*n^5, z.mem j=s.mem j) :
    Ready z tag P Q D T := by
  obtain ⟨a,b,c,d,e,f⟩ := hr
  have hl := sampleLength_le (by omega : 2≤n)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi := i.isLt
    have p := h.1 i
    dsimp only at p ⊢
    rw [eq _ (by omega),eq (1+2*n^2+s.mem (n^3+i.val)) (by omega),
      eq (1+21*n^2+_) (by omega),eq (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
      eq (1+4*n^2+_) (by omega)]
    exact p
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.1 i
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.2.1 i
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.2.2 i

def EdgeAt (mem : ℕ → ℕ) (l r : ℕ → Vertex n) (k : ℕ) :=
  mem (10*n^5+2*k)=(enc n (l k)).val ∧ mem (10*n^5+2*k+1)=(enc n (r k)).val

def Done (s : Data) (l r : ℕ → Vertex n) (M i : ℕ) (mem : ℕ → ℕ) :=
  (∀ j, j < dest n i ∨ dest n M ≤ j → mem j=s.mem j) ∧
  ∀ k < 4*M, 4*i ≤ k → EdgeAt mem l r k

theorem Done.next {l r : ℕ → Vertex n} {a : Data} {i : Fin M} (done : Done s l r M (i.val+1) a.mem)
    (frame : Frame a z (dest n i.val) 8)
    (out : ∀ k, 4*i.val ≤ k → k < 4*i.val+4 → EdgeAt z.mem l r k) :
    Done s l r M i.val z.mem := by
  have hi := i.isLt
  unfold Done dest at *
  refine ⟨fun j hj => (frame _ (by omega)).trans (done.1 _ (by omega)),?_⟩
  intro k hk lo
  by_cases h : k < 4*i.val+4
  · exact out _ lo h
  · unfold EdgeAt
    rw [frame _ (by omega),frame _ (by omega)]
    exact done.2 k hk (by omega)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem pair_run (r : Regs n s) (hr : Room n (radix A n)) (hm : M≤n^2) (hn : 0<n)
    (i : Fin M) (idx : s.reg 2=i.val) (ready : Ready s tag P Q D T)
    (fitsP : ∀ i : Fin M, s.mem (n^3+2*n^2+i.val) < radix A n)
    (fitsQ : ∀ i : Fin M, s.mem (n^3+3*n^2+i.val) < radix A n) :
    let p := proposals tag P Q D T
    ∃ z, Exec A X Y tape pairOp s 52 z ∧ z.reg 2=i.val ∧ Stable s z 21 ∧
      Frame s z (dest n i.val) 8 ∧ ∀ k, 4*i.val ≤ k → k < 4*i.val+4 →
        EdgeAt z.mem (left hn p) (right hn p) k := by
  intro p
  obtain ⟨u,e,su,ui,mu,ctrl,fields⟩ := fetch_run A X Y tape r hr hm i idx ready.1
    ready.2.1 ready.2.2 fitsP fitsQ
  obtain ⟨a,b,c,d,g,f⟩ := hr
  have hi := i.isLt
  have ru := r.move su
  obtain ⟨v,ev,⟨sv,mv⟩,out⟩ := route_run A X Y (dropTape tape 20) fields (by omega)
  have out' := decision_result ru.base ru.r30 ru.r31 ctrl out
  obtain ⟨z,ez,sz,zi,mz,w⟩ := write_run A X Y (dropTape (dropTape tape 20) 14) out'
    ((sv 1 (by decide)).trans ru.base.2.1) ((sv 2 (by decide)).trans ui)
    ((sv 28 (by decide)).trans ru.r28) (by unfold dest;omega)
  refine ⟨z,.seq e (.seq ev ez),zi,fun j hj => (sz j hj).trans ((sv j (by omega)).trans
    (su j hj)),fun j hj => (mz j hj).trans (congrFun (mv.trans mu) j),?_⟩
  exact words_pairs (p:=p) hn i w

set_option maxHeartbeats 850000 in
theorem generate_run (base : Base n s) (hr : Room n (radix A n)) (hm : M≤n^2) (hn : 0<n)
    (len : s.reg 34=M) (ready : Ready s tag P Q D T)
    (fitsP : ∀ i : Fin M, s.mem (n^3+2*n^2+i.val) < radix A n)
    (fitsQ : ∀ i : Fin M, s.mem (n^3+3*n^2+i.val) < radix A n) :
    let p := proposals tag P Q D T
    ∃ z, Exec A X Y tape generate s (20+(55*M+3)) z ∧ Stable s z 31 ∧
      Frame s z (10*n^5) (8*M) ∧ UF.Pairs z (10*n^5) (enc n) (left hn p) (right hn p) (4*M) := by
  intro p
  obtain ⟨a,ea,sa,ma,ra⟩ := setup_run A X Y tape base hr
  let I := Done s (left hn p) (right hn p) M
  have init : I M a.mem :=
    ⟨fun _ _ => congrFun ma _,fun _ hk h => (not_le_of_gt hk h).elim⟩
  have lim : M < radix A n := by obtain ⟨_,_,_,_,_,_⟩ := hr;omega
  have step (i) (hi : i < M) (v : Data) (w : ℕ → Fin (radix A n))
      (idx : v.reg 2=i) (sv : Stable a v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec A X Y w pairOp v 52 z ∧ z.reg 2=i ∧ Stable v z 21 ∧ I i z.mem := by
    have low (j) (hj : j < 10*n^5) := inv.1 j (Or.inl (by unfold dest; omega))
    have bound : n^3+4*n^2 < 10*n^5 := by obtain ⟨_,_,_,_,_,_⟩ := hr;omega
    obtain ⟨z,ez,zi,sz,frame,pairs⟩ := pair_run A X Y w (ra.move sv) hr hm hn
      ⟨i,hi⟩ idx (ready.move hr hm low) (fun j => (low _ (by have := j.isLt;omega)).trans_lt (fitsP j))
      (fun j => (low _ (by have := j.isLt;omega)).trans_lt (fitsQ j))
    exact ⟨z,ez,zi,sz,Done.next (a:=v) (i:=⟨i,hi⟩) inv frame pairs⟩
  obtain ⟨z,ez,sz,done⟩ := Count.exec_descend A X Y (dropTape tape 20) a 34 M pairOp 52 I
    ra.base.2.1 ra.base.2.2 ((sa _ (by decide)).trans len) lim init step
  refine ⟨z,.seq ea ez,fun j hj => (sz _ (by omega)).trans (sa _ hj),fun j hj =>
    done.1 j (by unfold dest; omega),fun k hk => done.2 k hk (by omega)⟩

end XYSort.RAM.Gap.Propose
end

-- Solutions.MixedForest
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M K : ℕ} {s : Data} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {T : RoundTape n}
def setupUF : List Prim :=
  [.bin 3 .mul 0 0,.bin 3 .mul 3 3,.bin 3 .mul 3 0,
   .const 4 10,.bin 24 .mul 4 3,.bin 20 .add 3 24,
   .const 4 4,.bin 21 .mul 4 0,.bin 25 .mul 4 34]

def build := Cmd.seq generate (.seq (straight setupUF) UF.batch)

theorem build_safe : ClockSafe build := by rfl

theorem build_det : ClockDeterministic build := by rfl

def Built (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n) (T : RoundTape n)
    (B : Batches tag P Q (lightR n) K) (z : Data) :=
  ∃ (D : HeavyData n M K) (hn : 0<n), HeavyOK tag P Q (lightR n) D ∧
    Ready z tag P Q D T ∧ Locked B D ∧
    let p := proposals tag P Q D T
    let l := left hn p
    let r := right hn p
    let lab := fun k => (Cross.step hn p k).z
    ScheduleOK tag P Q D T l r lab ∧ UF.Pairs z (10*n^5) (enc n) l r (4*M) ∧
      UF.AtTime z (11*n^5) (enc n) l r lab (4*M)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem setupUF_run (base : Base n s) (len : s.reg 34=M) (hr : Room n (radix A n))
    (hm : M≤n^2) :
    ∃ z, Exec A X Y tape (straight setupUF) s 9 z ∧ Stable s z 25 ∧ z.mem=s.mem ∧
      z.reg 20=11*n^5 ∧ z.reg 21=4*n ∧ z.reg 24=10*n^5 ∧ z.reg 25=4*M := by
  obtain ⟨a,b,c,d,e,f⟩ := hr
  have h2 : n^2<radix A n := by omega
  have h4 : n^4<radix A n := by omega
  have h5 : n^5<radix A n := by omega
  have f1 : 4<radix A n := by omega
  have f2 : 10<radix A n := by omega
  have f3 : 10*n^5<radix A n := by omega
  have f4 : n^5+10*n^5<radix A n := by omega
  have f5 : 4*n<radix A n := by omega
  have f6 : 4*M<radix A n := by omega
  refine ⟨_,straight_exec A X Y setupUF tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [setupUF,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠20 by omega,show j≠21 by omega,show j≠24 by omega,show j≠25 by omega,if_false]
  simp (config:={decide:=true}) only [setupUF,calculate,Prim.eval,Data.write,Op.eval,if_false,if_true,
    len,base.1,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,
    Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt f1,
    Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,
    Nat.mod_eq_of_lt f6]
  exact ⟨by omega,trivial⟩

set_option maxHeartbeats 1000000 in
theorem build_run (hn : 30 ≤ n) (ha : 6 ≤ A.factor) (hm : M≤n^2)
    (base : Base n s) (len : s.reg 34=M) (links : Links s tag P Q)
    (B : Batches tag P Q (lightR n) K) (batch : Batch.Out s B) (bits : FireBits s P Q T)
    (hp : ∀ i j, tag i = tag j → P i = P j → i = j)
    (hq : ∀ i j, tag i = tag j → Q i = Q j → i = j)
    (fitsP : ∀ i : Fin M, s.mem (n^3+2*n^2+i.val) < radix A n)
    (fitsQ : ∀ i : Fin M, s.mem (n^3+3*n^2+i.val) < radix A n) :
    ∃ u ≤ 1000*n^2+100*M*ell n, ∃ z, Exec A X Y tape build s u z ∧ Stable s z 31 ∧
      Frame s z (10*n^5) (2*n^5) ∧ Built tag P Q T B z := by
  obtain ⟨D,ok,hints,chosen⟩ := lock_of_marks B batch hp hq
  have ready : Ready s tag P Q D T := ⟨links,hints,bits⟩
  have pos : 0<n := by omega
  have hr := room A ha hn
  obtain ⟨u,eu,su,mu,arr⟩ := generate_run A X Y tape base hr hm pos len ready fitsP fitsQ
  have bu : Base n u := ⟨(su _ (by decide)).trans base.1,(su _ (by decide)).trans base.2.1,
    (su _ (by decide)).trans base.2.2⟩
  obtain ⟨v,ev,sv,mv,r20,r21,r24,r25⟩ := setupUF_run A X Y (dropTape tape (20+(55*M+3)))
    bu ((su 34 (by decide)).trans len) hr hm
  have bv : Base n v := ⟨(sv _ (by decide)).trans bu.1,(sv _ (by decide)).trans bu.2.1,
    (sv _ (by decide)).trans bu.2.2⟩
  let p := proposals tag P Q D T
  have arr' : UF.Pairs v (10*n^5) (enc n) (left pos p) (right pos p) (4*M) := by
    intro i hi;rw [mv];exact arr i hi
  obtain ⟨a,b,c,d,e,f⟩ := hr
  obtain ⟨t,cost,z,ez,sz,mz,done⟩ := UF.batch_run A X Y
    (dropTape (dropTape tape (20+(55*M+3))) 9) (fun k => (Cross.step pos p k).z) arr'
    le_rfl (by omega) (by omega) (Or.inr (by omega)) bv r20 r21 r24 r25
  have low (j) (hj : j < 10*n^5) : z.mem j=s.mem j := by
    rw [mz _ (Or.inl (by omega)),mv,mu _ (Or.inl hj)]
  refine ⟨20+(55*M+3)+(9+t),?_,z,.seq eu (.seq ev ez),fun j hj =>
    (sz _ (by omega)).trans ((sv _ (by omega)).trans (su _ hj)),?_,D,pos,ok,
    ready.move (room A ha hn) hm low,chosen,exact_schedule pos ok T,?_,done⟩
  · rw [show (20*ell n+83)*(4*M)=80*(M*ell n)+332*M by ring] at cost
    rw [show 100*M*ell n=100*(M*ell n) by ring]
    omega
  · intro j hj; rw [mz _ (by omega),mv,mu _ (by omega)]
  · intro i hi
    rw [mz _ (Or.inl (by omega)),mz _ (Or.inl (by omega))]
    exact arr' i hi

end XYSort.RAM.Gap.Propose
end

-- Solutions.PivotProject
section
namespace XYSort.Pivot.Project
open Matrix Finset
open scoped Classical
noncomputable section
variable {q M : ℕ} {K : Type} [Field K]
theorem cut_apply (Q : Mat q K) (a w : Vec q K) (k : Fin q) :
    (cut Q a k) *ᵥ w = (a ᵥ* Q) k • (Q *ᵥ w) - (a ⬝ᵥ Q *ᵥ w) • Q.col k := by
  rw [dotProduct_mulVec]
  ext i
  simp only [cut,mulVec,dotProduct,Matrix.of_apply,sub_mul,mul_assoc,
    sum_sub_distrib,← mul_sum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  ring

def Covers (g : Fin M → Vec q K) (P : Finset (Fin M)) (Q : Mat q K) :=
  (∀ w, Q *ᵥ w ∈ orthogonalRows g P) ∧
    (∀ w ∈ orthogonalRows g P, ∃ v, Q *ᵥ v=w)

theorem covers_empty (g : Fin M → Vec q K) : Covers g ∅ (1 : Mat q K) := by
  exact ⟨fun _ _ hx => (notMem_empty _ hx).elim,fun w _ => ⟨w,one_mulVec _⟩⟩

variable {g : Fin M → Vec q K} {P : Finset (Fin M)} {Q : Mat q K} {t : Fin M}
theorem Covers.addRow (cov : Covers g P Q) (k : Fin q) (nz : (g t ᵥ* Q) k ≠ 0) :
    Covers g (insert t P) (cut Q (g t) k) := by
  constructor
  · intro w i hi
    rw [cut_apply,map_sub,map_smul,map_smul]
    have hcol : Q.col k ∈ orthogonalRows g P := by
      rw [← mulVec_single_one]; exact cov.1 _
    rcases mem_insert.mp hi with rfl | h
    · change (g i ᵥ* Q) k * (g i ⬝ᵥ Q *ᵥ w) - (g i ⬝ᵥ Q *ᵥ w) * (g i ᵥ* Q) k = 0
      ring
    · rw [show rowTest (g i) (Q *ᵥ w)=0 from cov.1 w i h,
        show rowTest (g i) (Q.col k)=0 from hcol i h,smul_zero,smul_zero,sub_zero]
  · intro w hw
    have hw' : w ∈ orthogonalRows g P := fun i hi => hw i (mem_insert_of_mem hi)
    obtain ⟨v,hv⟩ := cov.2 _ hw'
    have ht : g t ⬝ᵥ w=0 := hw t (mem_insert_self _ _)
    refine ⟨((g t ᵥ* Q) k)⁻¹ • v,?_⟩
    rw [cut_apply,mulVec_smul,hv,dotProduct_smul,ht,smul_zero,zero_smul,sub_zero,
      smul_inv_smul₀ nz]

theorem Covers.nonzero (cov : Covers g P Q)
    (h : g t ∉ Submodule.span K (g '' ↑P)) : ∃ k, (g t ᵥ* Q) k ≠ 0 := by
  obtain ⟨w,hw⟩ := independent_row_witness g P t h
  obtain ⟨v,hv⟩ := cov.2 w w.property
  have eq : (g t ᵥ* Q) ⬝ᵥ v=1 := by rw [← dotProduct_mulVec,hv]; exact hw
  by_contra! no
  rw [show g t ᵥ* Q=0 from funext no,zero_dotProduct] at eq
  exact zero_ne_one eq

theorem Covers.next (cov : Covers g P Q) (h : g t ∉ Submodule.span K (g '' ↑P)) :
    Covers g (insert t P) (Project.next Q (g t)) := by
  obtain ⟨k,hk⟩ := cov.nonzero h
  have nz : (choices (g t ᵥ* Q)).Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  rw [Project.next,dif_pos nz]
  exact cov.addRow _ (mem_filter.mp (max'_mem _ nz)).2

theorem before_next (P : Finset (Fin M)) (t : Fin M) :
    before P (t.val+1) = if t∈P then insert t (before P t.val) else before P t.val := by
  unfold before
  split <;> rename_i h <;> ext j <;> by_cases e : j=t
  all_goals first | (subst j; simp [h]) | skip
  all_goals have neq : j.val ≠ t.val := fun v => e (Fin.ext v)
  all_goals simp only [mem_filter,mem_insert]; grind

theorem projector_covers (ind : ∀ i ∈ P, g i ∉ Submodule.span K (g '' ↑(before P i.val)))
    (l : ℕ) (hl : l≤M) : Covers g (before P l) (projector g P l) := by
  induction l with
  | zero => simpa [projector,before] using covers_empty g
  | succ l ih =>
    have lt : l<M := hl
    have prev := ih lt.le
    have step : before P (l+1) = if (⟨l,lt⟩ : Fin M)∈P then insert (⟨l,lt⟩ : Fin M) (before P l) else before P l := before_next P ⟨l,lt⟩
    rw [projector,dif_pos lt,step]
    split
    next h => exact Covers.next (t:=⟨l,lt⟩) prev (ind ⟨l,lt⟩ h)
    exact prev

end
end XYSort.Pivot.Project
end

-- Solutions.PivotVectorRisk
section
namespace XYSort.Pivot.Project
open Matrix Finset
open scoped Classical
noncomputable section
variable {q M p B : ℕ} {K : Type} [Field K] [Fintype K]
private theorem test_count (F : Vec q K →ₗ[K] K) (a : Vec q K) (ha : F a = 1) :
    Fintype.card {w : Probe q K // ∀ i, F (w i) = 0} * (Fintype.card K)^20 =
      Fintype.card (Probe q K) := by
  let E : Probe q K ≃ {w : Probe q K // ∀ i, F (w i) = 0} × (Fin 20 → K) :=
    { toFun := fun w =>
        (⟨fun i => w i - F (w i) • a,fun i => by simp [ha]⟩,fun i => F (w i))
      invFun := fun z i => z.1.val i + z.2 i • a
      left_inv := by intro w; funext i; simp
      right_inv := by
        intro z
        apply Prod.ext
        · apply Subtype.ext
          funext i
          simp [z.1.property,ha]
        · funext i; simp [z.1.property,ha] }
  have h := Fintype.card_congr E.symm
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  exact h

theorem hit_risk {g : Fin M → Vec q K} {P : Finset (Fin M)}
    (ind : ∀ i ∈ P, g i ∉ Submodule.span K (g '' ↑(before P i.val))) :
    ((univ.filter fun w : Probe q K => ¬ Hits g P w).card:ℝ) / Fintype.card (Probe q K)
      ≤ (P.card:ℝ)/(Fintype.card K:ℝ)^20 := by
  let a (t : Fin M) := g t ᵥ* projector g P t.val
  let miss (t : Fin M) := univ.filter (fun w : Probe q K => ∀ r, rowTest (a t) (w r)=0)
  have one (t : Fin M) (ht : t∈P) :
      (miss t).card * (Fintype.card K)^20 = Fintype.card (Probe q K) := by
    obtain ⟨k,hk⟩ := (projector_covers ind t.val t.isLt.le).nonzero (ind _ ht)
    let v : Vec q K := Pi.single k ((a t k)⁻¹)
    have hv : rowTest (a t) v=1 := by
      change a t ⬝ᵥ Pi.single k ((a t k)⁻¹) = 1
      rw [dotProduct_single,mul_inv_cancel₀ hk]
    have he := test_count (rowTest (a t)) v hv
    rw [Fintype.card_subtype] at he
    exact he
  have sub : univ.filter (fun w : Probe q K => ¬Hits g P w) ⊆ P.biUnion miss := by
    intro w hw
    have bad := (mem_filter.mp hw).2
    unfold Hits at bad
    push Not at bad
    obtain ⟨t,ht,h⟩ := bad
    refine mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨mem_univ _,fun r => ?_⟩⟩
    change (g t ᵥ* projector g P t.val) ⬝ᵥ w r=0
    rw [←dotProduct_mulVec,h r]
  have le : (univ.filter fun w : Probe q K => ¬Hits g P w).card * (Fintype.card K)^20 ≤
      P.card * Fintype.card (Probe q K) := by
    apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
    rw [sum_mul]
    exact le_of_eq ((sum_congr rfl one).trans (by simp))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)]
  exact_mod_cast le

theorem words_risk [Fact p.Prime] {g : Fin M → Vec q (ZMod p)} {P : Finset (Fin M)}
    (ind : ∀ i ∈ P, g i ∉ Submodule.span (ZMod p) (g '' ↑(before P i.val))) (fit : p≤B) :
    ∃ fail : Finset (Fin (20*q) → Fin B),
      (fail.card:ℝ) / Fintype.card (Fin (20*q) → Fin B)
        ≤ (P.card:ℝ)/(p:ℝ)^20 + (20*q:ℕ)*p/(B:ℝ) ∧
      ∀ w ∉ fail, Hits g P (probes q p w) := by
  let bad := univ.filter (fun w : Probe q (ZMod p) => ¬Hits g P w)
  let e := vecEquiv q p
  let event := bad.map e.symm.toEmbedding
  refine ⟨wordFailures B event, (word_sample fit event).trans ?_,?_⟩
  · have h := hit_risk ind
    rw [ZMod.card] at h
    unfold event
    rw [card_map,Fintype.card_congr e]
    exact add_le_add_left h _
  · intro w hw
    by_contra hn
    exact hw ((mem_wordFailures event w).mpr (.inr
      (mem_map_equiv.mpr (mem_filter.mpr ⟨mem_univ _,hn⟩))))

end
end XYSort.Pivot.Project
end

-- Solutions.PivotSeed
section
namespace XYSort.Pivot.Project
open Finset Filter PrefixHash RAM.WT Blocks
open scoped Classical
noncomputable section
variable {q M n B : ℕ} {g : Fin M → Fin q → ℤ} {P good : Finset (Fin M)}
theorem prime_order (hn : 2≤n) (p : Prime n) : n≤p.val ∧ p.val<n^2 := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp p.property).1
  exact ⟨lo,hi.trans_lt (by rw [Nat.sqrt_lt,←pow_add]; exact Nat.pow_lt_pow_right hn (by decide))⟩

theorem prime_count (hn : 2≤n) : Fintype.card (Prime n) ≤ n^2 :=
  (Fintype.card_le_of_injective (fun p : Prime n => (⟨p.val,(prime_order hn p).2⟩ : Fin (n^2)))
    (fun _ _ e => Subtype.ext (congrArg Fin.val e))).trans_eq (Fintype.card_fin _)

theorem one_bound {p k : ℕ} (hn : 40≤n) (hq : q≤2*n) (hk : k≤q)
    (fit : n^24≤B) (hp : n≤p) (up : p<n^2) :
    (k:ℝ)/(p:ℝ)^20+((20*q:ℕ):ℝ)*p/(B:ℝ) ≤ 1/(n:ℝ)^18+1/(n:ℝ)^18 := by
  have pos : 0<n := by omega
  have bp : 0<B := (Nat.pow_pos pos).trans_le fit
  have pp : 0<p := by omega
  apply add_le_add
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    have sq : k≤n^2 := by
      rw [pow_two]
      exact (hk.trans hq).trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast (Nat.mul_le_mul_right (n^18) sq).trans
      (by rw [←pow_add]; exact Nat.pow_le_pow_left hp 20 : n^2*n^18 ≤ p^20)
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    have bound : 20*q*p*n^18≤B := calc
      _ ≤ 20*(2*n)*n^2*n^18 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) up.le)
      _ = 40*n^21 := by ring
      _ ≤ n*n^21 := Nat.mul_le_mul_right _ hn
      _ = n^22 := by ring
      _ ≤ B := (Nat.pow_le_pow_right pos (by decide : 22≤24)).trans fit
    exact_mod_cast bound

theorem vector_law (hn : 40≤n) (hq : q≤2*n) (hk : P.card≤q) (sub : P⊆good)
    (fit : n^24≤B) (len : 20*q≤40*n) (g : Fin M → Fin q → ℤ) :
    ∃ bad : Finset (Seed n B), (bad.card:ℝ)/Fintype.card (Seed n B) ≤ 2/(n:ℝ)^8 ∧
      ∀ w ∉ bad, ∀ p : Prime n, valid g P good p →
        Hits (reduced g p) P (probes q p.val (tapePrefix len w)) := by
  have pos : 0<n := by omega
  have bp : 0<B := (Nat.pow_pos pos).trans_le fit
  let f := 1/(n:ℝ)^18+1/(n:ℝ)^18
  have one (p : Prime n) : ∃ bad : Finset (Seed n B),
      (bad.card:ℝ)/Fintype.card (Seed n B) ≤ f ∧
      ∀ w ∉ bad, valid g P good p →
        Hits (reduced g p) P (probes q p.val (tapePrefix len w)) := by
    by_cases h : valid g P good p
    · obtain ⟨lo,up⟩ := prime_order (by omega) p
      have fit' := up.le.trans ((Nat.pow_le_pow_right pos (by decide : 2≤24)).trans fit)
      obtain ⟨a,risk,ok⟩ := words_risk (g:=reduced g p) (P:=P)
        (fun t ht => (h t (sub ht)).mp ht) fit'
      refine ⟨univ.filter (fun w => tapePrefix len w ∈ a),?_,fun w hw _ => ok _
        (fun eq => hw (mem_filter.mpr ⟨mem_univ _,eq⟩))⟩
      rw [prefix_fraction bp len]
      exact risk.trans (one_bound hn hq hk fit lo up)
    · exact ⟨∅,by simp; unfold f; positivity,fun _ _ hp => (h hp).elim⟩
  choose a risk ok using one
  refine ⟨univ.biUnion a,?_,fun w hw p => ok p w
    (fun ha => hw (mem_biUnion.mpr ⟨p,mem_univ _,ha⟩))⟩
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)).trans
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply (sum_le_sum (fun p _ => risk p)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hcard : (Fintype.card (Prime n):ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast prime_count (by omega : 2≤n)
  apply (mul_le_mul_of_nonneg_right hcard (by unfold f; positivity : 0≤f)).trans
  unfold f
  rw [←add_div,←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hp : (n:ℝ)^10 ≤ (n:ℝ)^18 := by exact_mod_cast Nat.pow_le_pow_right pos (by decide : 10≤18)
  exact le_trans (le_of_eq (by ring : (n:ℝ)^2*(1+1)*n^8=2*n^10))
    (mul_le_mul_of_nonneg_left hp (by norm_num))

end
end XYSort.Pivot.Project
end

-- Solutions.PivotSeedLaw
section
namespace XYSort.Pivot.Project
open Finset Filter PrefixHash RAM.WT Blocks
open scoped Classical
noncomputable section
variable {q M n B : ℕ} {g : Fin M → Fin q → ℤ} {P good : Finset (Fin M)}
    {α : Fin M → Fin M → ℚ}
private theorem valid_card (h : PivotBasis (ratRows g) good P α) (hn : 2≤n)
    (hq : q≤n^50) (hg : ∀ t∈good, ∀ j, (g t j).natAbs ≤ n^50) :
    (univ.filter fun p : Prime n => decide (valid g P good p) ≠ true).card ≤ 100*q*ell n+1 := by
  obtain ⟨z,hz,sz,ok⟩ := modular_basis h hn hq hg
  have v : z < 2^(100*q*ell n+1) := sz.trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  apply le_trans _ (prime_factor_count hz v)
  apply card_le_card_of_injOn (fun p : Prime n => p.val)
  · intro p hp
    refine Nat.mem_primeFactors.mpr ⟨primes_prime _ p.property,?_,hz.ne'⟩
    by_contra no
    have goodp : valid g P good p := ok p.val no
    exact (mem_filter.mp hp).2 (decide_eq_true goodp)
  · exact Subtype.val_injective.injOn

set_option maxHeartbeats 800000 in
theorem seed_law :
    ∀ᶠ n : ℕ in atTop, ∀ {M q B : ℕ} {g : Fin M → Fin q → ℤ}
        {P good : Finset (Fin M)} {α : Fin M → Fin M → ℚ},
      PivotBasis (ratRows g) good P α → q ≤ Cross.sourceLimit n →
      (∀ t∈good, ∀ j, (g t j).natAbs ≤ n^50) → n^24≤B →
      ∃ (len : 20*q≤40*n) (bad : Finset (Seed n B)),
        (bad.card:ℝ)/Fintype.card (Seed n B) ≤ 4/(n:ℝ)^8 ∧ ∀ w∉bad, Reliable g P good len w := by
  filter_upwards [Cross.pivot_probability,PrefixHash.eventually_primes_nonempty,
    Cross.source_two_le,eventually_ge_atTop 40,eventually_prime_miss] with n bound ne count hn miss
  intro M q B g P good α h hq hg fit
  have pos : 0<n := by omega
  have bp : 0<B := (Nat.pow_pos pos).trans_le fit
  have small : q≤2*n := hq.trans count
  have sq : 2*n≤n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have dim : q≤n^50 := small.trans (sq.trans (Nat.pow_le_pow_right pos (by decide)))
  have len : 20*q≤40*n := by omega
  have big : n^4+3≤B := by
    have pow := (Nat.pow_le_pow_right pos (by decide : 5≤24)).trans fit
    rw [pow_succ'] at pow
    have := Nat.mul_le_mul_right (n^4) hn
    have := Nat.pow_pos (n:=4) pos
    omega
  have : Nonempty (Prime n) := by obtain ⟨p,hp⟩ := ne; exact ⟨⟨p,hp⟩⟩
  let f (p : Prime n) := decide (valid g P good p)
  let event := univ.filter fun x : Tape (primes n) => majority40 (f ∘ x) ≠ some true
  have fail : (event.card:ℝ)/Fintype.card (Tape (primes n)) ≤ 1/(n:ℝ)^10 := by
    apply (majority40_bound f true).trans
    apply le_trans _ (bound q hq)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity) _ _
    rw [Fintype.card_coe]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (valid_card h (by omega) dim hg))
      (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨a,ha,aok⟩ := primeTape_law (by omega) bp ne event (miss B big) fail
  obtain ⟨v,hv,vok⟩ := vector_law hn small h.size h.subset fit len g
  let primesBad := a.map (chunks n B).symm.toEmbedding
  refine ⟨len,primesBad ∪ v,?_,?_⟩
  · apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)).trans
    rw [Nat.cast_add,add_div]
    have ha' : (primesBad.card:ℝ)/Fintype.card (Seed n B) ≤ 1/(n:ℝ)^8+1/(n:ℝ)^10 := by
      rw [show primesBad.card=a.card from card_map _,Fintype.card_congr (chunks n B)]
      exact ha
    apply (add_le_add ha' hv).trans
    have smallpow : 1/(n:ℝ)^10 ≤ 1/(n:ℝ)^8 := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by exact_mod_cast Nat.pow_le_pow_right pos (by decide : 8≤10))
    apply (add_le_add_left (add_le_add_right smallpow _) _).trans_eq
    ring
  · intro w hw
    have hw₁ : chunks n B w ∉ a := fun ha => hw (mem_union_left _ (mem_map_equiv.mpr ha))
    have hw₂ : w ∉ v := fun hv => hw (mem_union_right _ hv)
    obtain ⟨x,hx,sel⟩ := aok _ hw₁
    have maj : majority40 (f ∘ x) = some true :=
      Classical.byContradiction fun no => hx (mem_filter.mpr ⟨mem_univ _,no⟩)
    refine ⟨x,fun i => (sel i).2,lt_of_le_of_lt (card_le_card ?_)
      ((majority40_eq_some_iff _ _).mp maj)⟩
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun eq => ?_⟩
    have vi : valid g P good (x i) := of_decide_eq_true eq
    exact (mem_filter.mp hi).2 ⟨vi,vok w hw₂ _ vi⟩

end
end XYSort.Pivot.Project
end

-- Solutions.UnionOracle
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem forward_safe : ClockSafe forward := by rfl

theorem forward_det : ClockDeterministic forward := by rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTranspose
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ}
theorem reverse_safe : ClockSafe reverse := by rfl

theorem reverse_det : ClockDeterministic reverse := by rfl

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotUpdate
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
theorem update_safe : ClockSafe update := rfl

theorem update_det : ClockDeterministic update := rfl

theorem reset_safe : ClockSafe reset := rfl

theorem reset_det : ClockDeterministic reset := rfl

end XYSort.RAM.PJ
end

-- Solutions.PivotCache
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p a b : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
theorem cache_safe (safe : ClockSafe eval) : ClockSafe (cache eval) := by
  have h : ClockSafe (evalOne eval) := Bool.and_eq_true_iff.mpr ⟨rfl,safe⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h,rfl⟩⟩

theorem cache_det (det : ClockDeterministic eval) : ClockDeterministic (cache eval) := by
  have h : ClockDeterministic (evalOne eval) := Bool.and_eq_true_iff.mpr ⟨rfl,det⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨h,rfl⟩⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotRefresh
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix
variable {n M q p B : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval back : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
theorem refresh_safe (he : ClockSafe eval) (hb : ClockSafe back) : ClockSafe (refresh eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨hb,
    Bool.and_eq_true_iff.mpr ⟨update_safe,cache_safe he⟩⟩⟩

theorem refresh_det (he : ClockDeterministic eval) (hb : ClockDeterministic back) :
    ClockDeterministic (refresh eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨hb,
    Bool.and_eq_true_iff.mpr ⟨update_det,cache_det he⟩⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotFire
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
variable {n M q p B : ℕ} {D : Data → Prop} {s v z : Data}
    {Φ : Input n → Fin q → ℤ} {eval back : Cmd} {cost : ℕ}
    {P Q : Fin M → IndexPair n} {tag : Fin M → Fin (matchingCount n)} {good : Finset (Fin M)}
theorem checkRow_safe : ClockSafe checkRow := rfl

theorem checkRow_det : ClockDeterministic checkRow := rfl

theorem process_safe (he : ClockSafe eval) (hb : ClockSafe back) : ClockSafe (process eval back) :=
  Bool.and_eq_true_iff.mpr ⟨checkRow_safe,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨refresh_safe he hb,rfl⟩⟩⟩

theorem process_det (he : ClockDeterministic eval) (hb : ClockDeterministic back) :
    ClockDeterministic (process eval back) :=
  Bool.and_eq_true_iff.mpr ⟨checkRow_det,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨refresh_det he hb,rfl⟩⟩⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotRows
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
theorem scan_safe (he : ClockSafe eval) (hb : ClockSafe back) : ClockSafe (scan eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨process_safe he hb,rfl⟩⟩

theorem scan_det (he : ClockDeterministic eval) (hb : ClockDeterministic back) :
    ClockDeterministic (scan eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨process_det he hb,rfl⟩⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotTrial
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
open scoped Classical
variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
theorem trial_safe (he : ClockSafe eval) (hb : ClockSafe back) : ClockSafe (trial eval back) :=
  Bool.and_eq_true_iff.mpr ⟨reset_safe,Bool.and_eq_true_iff.mpr ⟨cache_safe he, scan_safe he hb⟩⟩

theorem trial_det (he : ClockDeterministic eval) (hb : ClockDeterministic back) :
    ClockDeterministic (trial eval back) :=
  Bool.and_eq_true_iff.mpr ⟨reset_det,Bool.and_eq_true_iff.mpr ⟨cache_det he, scan_det he hb⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotChoose
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot Pivot.Project Matrix Finset
open scoped Classical
variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
theorem choose_safe (he : ClockSafe eval) (hb : ClockSafe back) : ClockSafe (chooseTrial eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨WT.primeSelect_safe,
    Bool.and_eq_true_iff.mpr ⟨rfl,trial_safe he hb⟩⟩⟩

theorem choose_det (he : ClockDeterministic eval) (hb : ClockDeterministic back) :
    ClockDeterministic (chooseTrial eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨WT.primeSelect_det,
    Bool.and_eq_true_iff.mpr ⟨rfl,trial_det he hb⟩⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotVotes
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot Pivot.Project Matrix Finset PrefixHash
open scoped Classical
variable {n M q p N : ℕ} {D : Data → Prop} {s v z : Data}
    {eval back : Cmd} {cost : ℕ}
theorem voting_safe (he : ClockSafe eval) (hb : ClockSafe back) : ClockSafe (voting eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨choose_safe he hb,rfl⟩⟩

theorem voting_det (he : ClockDeterministic eval) (hb : ClockDeterministic back) :
    ClockDeterministic (voting eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨choose_det he hb,rfl⟩⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.AfterOrder
section
namespace XYSort.RAM.Gap
open MS Finset Filter
variable {n C : ℕ}
theorem matching_bound_eventual : ∀ᶠ n : ℕ in atTop, matchingCount n ≤ n := by
  filter_upwards [eventually_polylog 29 1 (by decide),eventually_ge_atTop 2] with n log hn
  have := (parameter_bounds hn).1
  rw [pow_one] at log; unfold matchingCount; omega

end XYSort.RAM.Gap
end

-- Solutions.LightMachine
section
namespace XYSort.RAM.Request
open MS Endpt
set_option exponentiation.threshold 1100
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def cmd : Cmd := .seq root (.seq denCmd (.seq logCmd (.seq (straight pack) sweep)))

def cost (n M : ℕ) := rootTime n + (denTime n + (logTime n + (14+sweepTime n M)))

theorem safe : ClockSafe cmd := rfl

theorem det : ClockDeterministic cmd := rfl

theorem time_bound (hn : 32≤n) (hm : M≤sampleLength n) : cost n M ≤ 5000*n^2 := by
  have h := sweep_bound hn hm
  have h1 := hpar_le hn
  have h2 := level_le n
  have h3 := (ell_space hn).2
  have h4 : n ≤ n^2 := by rw [sq];exact Nat.le_mul_of_pos_right n (by omega)
  unfold cost rootTime denTime logTime
  omega

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1600000 in
theorem pack_run (sp : Space U n) (base : Base n s) (r3 : s.reg 3=2*n) (r4 : s.reg 4=den n)
    (r5 : s.reg 5=ell n) :
    ∃ z, Exec U X Y tape (straight pack) s 14 z ∧ Kept s z ∧ z.mem=s.mem ∧
      Columns n z ∧ z.reg 20=1 := by
  obtain ⟨hn,fit,small,mid,big,rad⟩ := sp
  have cnt := (count_bound (n:=n) (by omega)).1
  have le := (Nat.le_mul_of_pos_right (count n) (show 0<2*n by omega)).trans fit
  have eq : (ell n+1+(ell n+1)+1)*ell n=count n := by
    unfold count roundCount
    rw [four_clog hn, two_mul]
  have sub : (count n+radix U n-1)%radix U n=count n-1 := by
    rw [show count n+radix U n-1=count n-1+radix U n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have h3 := (ell_space hn).2
  have n2 : n*n=n^2 := (sq _).symm
  have n3 : n^2*n=n^3 := by ring
  have n4 : n^2*n^2=n^4 := by ring
  have eq2 : n^2+n^2=2*n^2 := (two_mul _).symm
  have eq4 : 1+2*n^2+2*n^2=1+4*n^2 := by omega
  have eq3 : n^3+2*n^2+n^2=n^3+3*n^2 := by omega
  let a := calculate U X Y tape s pack
  have keep (j : ℕ) (h : j≤1 ∨ j=3 ∨ j=4 ∨ j=9 ∨ 25≤j) : a.reg j=s.reg j := by
    simp only [a,pack,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠5 by omega,
      show j≠6 by omega,show j≠15 by omega,show j≠16 by omega,show j≠17 by omega,
      show j≠18 by omega,show j≠19 by omega,show j≠20 by omega,if_false]
  have kept : Kept s a := fun j hj => keep _ (by omega)
  refine ⟨a,straight_exec U X Y pack tape s,kept,rfl,
    ⟨⟨kept.base base,?_,(keep _ (by decide)).trans r3,(keep _ (by decide)).trans r4,?_⟩,
      ?_,?_,?_,?_,?_⟩,Nat.mod_eq_of_lt (by omega)⟩
  all_goals
    simp (config := {decide := true}) only [a,pack,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,base.2.1,r5,eq,sub,n2,n3,n4,eq2,eq4,eq3,ptrP,ptrQ,
      Nat.mod_eq_of_lt (show ell n+1<radix U n by omega),
      Nat.mod_eq_of_lt (show ell n+1+(ell n+1)<radix U n by omega),
      Nat.mod_eq_of_lt (show ell n+1+(ell n+1)+1<radix U n by omega),
      Nat.mod_eq_of_lt (show count n<radix U n by omega),
      Nat.mod_eq_of_lt (show n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show n^3<radix U n by omega),
      Nat.mod_eq_of_lt (show n^4<radix U n by omega),
      Nat.mod_eq_of_lt (show 2*n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show 1+2*n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show 1+4*n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show n^3+2*n^2<radix U n by omega),
      Nat.mod_eq_of_lt (show n^3+3*n^2<radix U n by omega)]

set_option maxHeartbeats 1200000 in
theorem run (w : Words U n (n^2)) (sp : Space U n) (hn : 2^1000≤n)
    (hm : M≤sampleLength n) (input : RowInput U s w tag P Q) :
    ∃ z, Exec U X Y tape cmd s (cost n M) z ∧ Kept s z ∧ Frame s z (ptrP n) (2*n^2) ∧
      ∀ i, Flags z P Q (drawn (U:=U) sp.fit w) i := by
  have sz := hm.trans (sampleLength_le (by have := sp.hn;omega))
  obtain ⟨a,ea,sa,ma,h6⟩ := root_run U X Y tape s sp hn input.base
  let ta := dropTape tape (rootTime n)
  obtain ⟨b,eb,sb,mb,h4⟩ := den_run U X Y ta a sp (sa.base input.base) h6
  let tb := dropTape ta (denTime n)
  obtain ⟨c,ec,sc,mc,r3,r4,r5⟩ := log_run U X Y tb b sp ((sa.trans sb).base input.base) h4
  let tc := dropTape tb (logTime n)
  obtain ⟨d,ed,sd,md,col,r20⟩ := pack_run U X Y tc c sp (((sa.trans sb).trans sc).base input.base) r3 r4 r5
  have keep := ((sa.trans sb).trans sc).trans sd
  have mem := md.trans (mc.trans (mb.trans ma))
  have links := links_move (z:=d) input.src sz sp.hn (fun j _ => congrFun mem j)
  have r34 := (keep _ (by decide)).trans input.count
  have loaded : Loaded (U:=U) d w := fun j => (congrFun mem _).trans (input.seeds j)
  obtain ⟨z,ez,sz',fr,flags⟩ := sweep_run U X Y (dropTape tc 14) d w sp sz col links r20 r34 loaded
  exact ⟨z,.seq ea (.seq eb (.seq ec (.seq ed ez))),keep.trans sz',
    fun j hj => (fr _ hj).trans (congrFun mem j),flags⟩

end XYSort.RAM.Request
end

-- Solutions.LightJoint
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n : ℕ}
theorem fits_half (hn : 16 ≤ n) (hbudget : 20*(ell n)^2 ≤ n) :
    count n * (2*n) ≤ n^2/2 := by
  have := (count_bound hn).2
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  calc
    _ = (4*count n)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (sq _).symm

set_option maxHeartbeats 1000000 in
theorem joint (U : Program) (hn : 16 ≤ n) (hs : count n * (2*n) ≤ n^2)
    (half : count n * (2*n) ≤ n^2/2) (B : Finset (RoundTape n × Words U n (spare n))) :
    ((univ.filter fun w : Words U n (n^2) => (drawn (U:=U) hs w,tail U w) ∈ B).card : ℝ) /
      Fintype.card (Words U n (n^2)) =
      (B.card:ℝ) / Fintype.card (RoundTape n × Words U n (spare n)) := by
  have inj : Function.Injective (spareSlot n) := by
    intro i j eq
    have h := congrArg Fin.val eq
    dsimp only [spareSlot] at h
    exact Fin.ext (Nat.add_left_cancel h)
  have disjoint (i : Slot n) (j : Fin (spare n)) : slot hs i ≠ spareSlot n j := by
    intro eq
    have h := congrArg Fin.val eq
    dsimp only [slot,spareSlot] at h
    have := offset_lt (stage i.1 i.2.1) i.2.2.1 i.2.2.2
    omega
  obtain ⟨d,hd⟩ := den_dvd U hn
  rw [mul_comm] at hd
  have pd : 0<d := Nat.pos_of_mul_pos_right (hd ▸ radix_pos U n)
  let _ : NeZero d := ⟨pd.ne'⟩
  let lo := (finCongr hd).trans finProdFinEquiv.symm
  let e := ((Equiv.refl (Slot n)).arrowCongr lo).trans
    ((Equiv.arrowProdEquivProdArrow (Slot n) (fun _ => Fin d) (fun _ => Fin (den n))).trans
      (Equiv.prodCongr (Equiv.refl _) (viewEquiv n)))
  let f := (Equiv.prodCongr e (Equiv.refl (Words U n (spare n)))).trans (Equiv.prodAssoc _ _ _)
  let A := univ.filter fun w : (Slot n → Fin (radix U n)) × Words U n (spare n) => (f w).2 ∈ B
  have eq : (univ.filter fun w : Words U n (n^2) => (drawn (U:=U) hs w,tail U w) ∈ B) =
      (univ.filter fun w : Fin (n^2) → Fin (radix U n) => (w ∘ slot hs,w ∘ spareSlot n) ∈ A) := by
    ext w
    simp only [mem_filter,mem_univ,true_and,A]
    rfl
  rw [eq,joint_indexed_slots (radix_pos U n) _ _ (slot_inj hs) inj disjoint]
  convert fraction f B using 4

end XYSort.RAM.Request
end

-- Solutions.LightBatches
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed Finset Filter
open scoped Classical
set_option exponentiation.threshold 1100
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def prepare : Cmd := .seq cmd Batch.scan

theorem prepare_safe : ClockSafe prepare := Bool.and_eq_true_iff.mpr ⟨safe,Batch.scan_safe⟩

theorem prepare_det : ClockDeterministic prepare := Bool.and_eq_true_iff.mpr ⟨det,Batch.scan_det⟩

structure Prepared (U : Program) (s z : Data) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (T : RoundTape n) : Prop where
  base : Base n z
  registers : ∀ j, 32≤j → j≠35 → z.reg j=s.reg j
  frame : ∀ j, (j<ptrP n ∨ ptrP n+2*n^2≤j) → (j<2*n^4 ∨ 4*n^4+4*n^5≤j) → z.mem j=s.mem j
  links : Links z tag P Q
  bits : Propose.FireBits z P Q T
  fitsP : ∀ i : Fin M, z.mem (n^3+2*n^2+i.val) < radix U n
  fitsQ : ∀ i : Fin M, z.mem (n^3+3*n^2+i.val) < radix U n
  batches : ∃ K, ∃ B : Batches tag P Q (lightR n) K, Batch.Out z B

set_option maxHeartbeats 1300000 in
theorem prepare_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (w : Words U n (n^2)) (sp : Space U n) (hn : 2^1000≤n) (hf : 70≤U.factor)
    (hm : M≤sampleLength n) (hq : matchingCount n≤n) (input : RowInput U s w tag P Q) :
    ∃ t ≤ 6000*n^2, ∃ z, Exec U X Y tape prepare s t z ∧ Prepared U s z tag P Q (drawn (U:=U) sp.fit w) := by
  have large := sp.hn
  have mid := sp.mid
  have big := sp.big
  have sm := sp.small
  have rad := sp.rad
  have sz := hm.trans (sampleLength_le (by omega))
  have cost1 := time_bound large hm
  obtain ⟨v,ev,kv,fv,flags⟩ := run U X Y tape s w sp hn hm input
  have links := links_move (z:=v) input.src sz large (fun j hj => fv _ (Or.inl hj))
  have fresh (j : ℕ) (h : 2*n^4≤j) (h' : j<4*n^4) : v.mem j=0 :=
    (fv _ (by unfold ptrP;omega)).trans (input.zero _ (by omega) (by omega))
  obtain ⟨u,hu,z,ez,base,reg,fz,batches⟩ :=
    Batch.scan_correct U X Y (dropTape tape (cost n M)) (by omega) (by omega) sz hq
      (kv.base input.base) ((kv _ (by decide)).trans input.count) links fresh
  have pp (i : Fin M) : z.mem (n^3+2*n^2+i.val) = v.mem (ptrP n+i.val) := fz _ (by omega)
  have qq (i : Fin M) : z.mem (n^3+3*n^2+i.val) = v.mem (ptrQ n+i.val) := fz _ (by omega)
  refine ⟨cost n M+u,by omega,z,.seq ev ez,base,fun j hj ne => (reg _ hj ne).trans (kv _ (by omega)),
    fun j h1 h2 => (fz _ (by omega)).trans (fv _ h1),
    links_move links sz large (fun j hj => fz _ (by unfold ptrP at hj;omega)),
    ⟨?_,?_⟩,?_,?_,batches⟩
  · intro i; rw [pp];exact (flags i).2.2.1
  · intro i; rw [qq];exact (flags i).2.2.2
  · intro i; rw [pp];exact (flags i).1.trans_lt (by omega)
  · intro i; rw [qq];exact (flags i).2.1.trans_lt (by omega)

end XYSort.RAM.Request
end

-- Solutions.LightSystemRAM
section
namespace XYSort.RAM.Request
open Cross Signed Finset
open scoped Classical
variable {n M K : ℕ} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {D : HeavyData n M K} {T : RoundTape n} {l r : ℕ → Vertex n}
    {lab : ℕ → MixedCoord n M K → ℤ}
theorem retained_mem (j : Fin M) : j ∈ retained l r lab ↔
    ∃ k ∈ Forest.kept l r lab (4*M), lab k (.inr j) ≠ 0 := by
  simp only [retained,mem_filter,mem_univ,true_and]

theorem retained_bound (h : HeavyOK tag P Q (lightR n) D)
    (s : ScheduleOK tag P Q D T l r lab) : (retained l r lab).card ≤ 12*n := by
  classical
  let used (k : ℕ) := univ.filter fun j : Fin M => j ∉ D.G ∧ lab k (.inr j) ≠ 0
  let R := Forest.kept l r lab (4*M)
  have small (k : ℕ) (hk : k ∈ R) : (used k).card ≤ 2 := by
    obtain ⟨S,hs,zero⟩ := (s.2.2 k ((Forest.mem_kept _ _ _).mp hk).1).2.2.2.1
    apply le_trans _ hs
    apply card_le_card
    intro j hj
    obtain ⟨out,nz⟩ := (mem_filter.mp hj).2
    exact of_not_not fun h' => nz (zero _ out h')
  have cap := Forest.support_count l r lab used (4*M) 2 small
  rw [vertex_card] at cap
  have sub : retained l r lab ⊆ D.G ∪ R.biUnion used := by
    intro j hj
    obtain ⟨k,hk,nz⟩ := (retained_mem _).mp hj
    by_cases hg : j ∈ D.G
    · exact mem_union_left _ hg
    · exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,hg,nz⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans ((Nat.add_le_add h.gaps cap).trans (by omega)))

theorem actual_system (hn : 16 ≤ n) (h : HeavyOK tag P Q (lightR n) D)
    (s : ScheduleOK tag P Q D T l r lab) (useful : Useful tag P Q T) :
    System P Q D T (accepted tag P Q l r) (retained l r lab)
      (formula (Forest.scan l r lab (4*M))) := by
  classical
  obtain ⟨vol,E,loss,con⟩ := useful
  let Φ := formula (Forest.scan l r lab (4*M))
  let G := retained l r lab
  let good := accepted tag P Q l r
  have hg := retained_bound h s
  obtain ⟨inputs,size⟩ := mixed_size hn h vol hg
  have ins (x : Input n) (u : Source n K) (hu : u ∉ sources D T) : Φ x (.inl u) = 0 := by
    have hz := Forest.untouched l r lab (.inl u) (4*M) (fun k hk _ => (s.2.2 k hk).2.1 u hu)
    simp [Φ,formula,Forest.phi,hz]
  have gaps (x : Input n) (j : Fin M) (hj : j ∉ G) : Φ x (.inr j) = 0 := by
    have hz : ∀ k < 4*M, Forest.taken l r lab k → lab k (.inr j) = 0 := by
      intro k hk took
      by_contra nz
      exact hj ((retained_mem _).mpr ⟨k,(Forest.mem_kept _ _ _).mpr ⟨hk,took⟩,nz⟩)
    have zero := Forest.untouched l r lab (.inr j) (4*M) hz
    simp [Φ,formula,Forest.phi,zero]
  have sub : univ \ E ⊆ good := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(Classical.em (LightAt tag P Q (lightR n) i)).symm.imp
      id (con l r s.1 i (mem_sdiff.mp hi).2)⟩
  have both (i : Fin M) (hi : i ∈ good) : LightPaired P Q l r i ∨ HeavyPaired P Q D l r i :=
    ((mem_filter.mp hi).2.imp (s.2.1 i) id).symm
  have rows (i) (hi : i ∈ good) := s.row_spec hn i (both i hi)
  refine ⟨?_,hg,s.formula_mass hn,inputs,size,ins,gaps,?_,?_,?_⟩
  · have ht := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at ht
    change M-good.card ≤ _
    omega
  · intro i hi
    rw [compact_mass P Q Φ _ G i ins gaps]
    exact (rows i hi).1
  · intro i hi j hj
    exact le_of_not_gt (fun e => hj ((rows i hi).2.1 _ e))
  · intro i hi a
    rw [compact_identity P Q Φ _ G i ins gaps]
    exact (rows i hi).2.2 a

end XYSort.RAM.Request
end

-- Solutions.LightInterface
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed Finset Filter
variable {n M K : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def FitsSystems (body : Cmd) (d f e : ℕ) : Prop :=
  ClockSafe body ∧ ClockDeterministic body ∧
  ∀ᶠ n : ℕ in atTop, ∀ (U : Program), f ≤ U.factor → ∀ (M : ℕ), M ≤ sampleLength n →
    ∀ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i=tag j → P i=P j → i=j) →
      (∀ i j, tag i=tag j → Q i=Q j → i=j) →
      ∀ (X Y : Fin n → ℝ) (ε : ℝ), Perturbation X Y queryArity ε →
      let a := fun t : Input n => if t.1 then perturbY Y ε t.2 else perturbX X ε t.2
      (∀ i, 0 < gap P Q a i) → Monotone (gap P Q a) →
      ∀ T : RoundTape n, Useful tag P Q T →
      ∃ bad : Finset (Words U n (spare n)),
        (bad.card:ℝ) / Fintype.card (Words U n (spare n)) ≤ (e:ℝ)/(n:ℝ)^5 ∧
        ∀ v ∉ bad, ∀ s, SystemInput U s v tag P Q T →
        ∀ (tape : ℕ → Fin (radix U n)),
        ∃ t ≤ d*budget n, ∃ z, Exec U X Y tape body s t z ∧
          ∃ A B, RowOutput P Q s z A B

end XYSort.RAM.Request
end

-- Solutions.PivotCompact
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Finset
open scoped Classical
variable {n M q p N : ℕ} {s v z : Data} {P : Finset (Fin M)}
theorem compact_safe : ClockSafe compact := rfl

theorem compact_det : ClockDeterministic compact := rfl

end XYSort.RAM.PJ
end

-- Solutions.PivotRecovery
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Finset
open scoped Classical
variable {n M q N : ℕ} {D : Data → Prop} {s z : Data} {P : Finset (Fin M)}
    {eval back : Cmd} {cost : ℕ}
theorem recovery_safe (he : ClockSafe eval) (hb : ClockSafe back) : ClockSafe (recovery eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨voting_safe he hb,compact_safe⟩⟩⟩,rfl⟩⟩

theorem recovery_det (he : ClockDeterministic eval) (hb : ClockDeterministic back) :
    ClockDeterministic (recovery eval back) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr ⟨voting_det he hb,compact_det⟩⟩⟩⟩⟩,rfl⟩⟩

end XYSort.RAM.PJ
end

-- Solutions.LightBuild
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed
set_option exponentiation.threshold 1100
variable {n M K : ℕ} {U : Program} {s v z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K} {T : RoundTape n}
theorem batch_move (room : Propose.Room n (radix U n)) (hm : M≤n^2) (hq : matchingCount n≤n)
    (batch : Batch.Out s B) (size : z.reg 35=s.reg 35) (mem : ∀ j<10*n^5, z.mem j=s.mem j) :
    Batch.Out z B := by
  obtain ⟨hn,small,mid,big,_,_⟩ := room
  have high : 30*n^4 ≤ n^5 := by rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ hn
  have k := (Nat.le_mul_of_pos_right K (show 0<lightR n from Nat.succ_pos _)).trans batch.work
  have skip (j : Fin K) : Batch.label B j < 4*n^3 := Batch.key_lt tag P Q hq _
  have lr : lightR n≤4*n := by
    have a := (lightR_range (n:=n) (by omega)).2.2
    exact le_trans (by rw [sq];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) a
  refine ⟨size.trans batch.size,batch.work,?_,?_,?_,?_,?_,batch.number,batch.orderLog,?_⟩
  · intro j;rw [mem _ (by omega),batch.keys]
  · intro j;rw [mem _ (by omega),batch.times]
  · intro j i
    have le := Nat.mul_le_mul_right (n^2) (skip j).le
    rw [show 4*n^3*n^2=4*n^5 by ring] at le
    rw [mem _ (by omega),batch.occs]
  · intro j;have := skip j;rw [mem _ (by omega),batch.lookup]
  · intro i;rw [mem _ (by omega)];exact batch.mark _
  · intro i;rw [mem _ (by omega)];exact batch.latest _

theorem rows_mul (hn : 32≤n) (hm : M≤sampleLength n) : M*ell n ≤ n^2+1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have den : 0<sampleDenom n := by unfold sampleDenom Lpar; positivity
  have hd : ell n ≤ sampleDenom n := by
    unfold sampleDenom Lpar
    rw [←pow_mul]
    simpa using Nat.pow_le_pow_right p (by decide : 1≤2*4)
  exact (Nat.mul_le_mul_left _ hd).trans ((Nat.le_div_iff_mul_le den).mp hm)

structure BeforeMark (U : Program) (s z : Data) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (T : RoundTape n) : Prop where
  base : Base n z
  registers : ∀ j, 32≤j → j≠35 → z.reg j=s.reg j
  frame : ∀ j, (j<ptrP n ∨ ptrP n+2*n^2≤j) → (j<2*n^4 ∨ 12*n^5≤j) → z.mem j=s.mem j
  fitsP : ∀ i : Fin M, z.mem (n^3+2*n^2+i.val) < radix U n
  fitsQ : ∀ i : Fin M, z.mem (n^3+3*n^2+i.val) < radix U n
  forest : ∃ K, ∃ B : Batches tag P Q (lightR n) K,
    Batch.Out z B ∧ Propose.Built tag P Q T B z

def makeForest : Cmd := .seq prepare Propose.build

theorem forest_safe : ClockSafe makeForest := Bool.and_eq_true_iff.mpr ⟨prepare_safe,Propose.build_safe⟩

theorem forest_det : ClockDeterministic makeForest :=
  Bool.and_eq_true_iff.mpr ⟨prepare_det,Propose.build_det⟩

set_option maxHeartbeats 1100000 in
theorem forest_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (w : Words U n (n^2)) (sp : Space U n) (hn : 2^1000≤n) (hf : 70≤U.factor)
    (hm : M≤sampleLength n) (hq : matchingCount n≤n) (input : RowInput U s w tag P Q)
    (hp : ∀ i j, tag i=tag j → P i=P j → i=j)
    (hq' : ∀ i j, tag i=tag j → Q i=Q j → i=j) :
    ∃ t ≤ 8000*n^2, ∃ z, Exec U X Y tape makeForest s t z ∧
      BeforeMark U s z tag P Q (drawn (U:=U) sp.fit w) := by
  have large := sp.hn
  have sz := hm.trans (sampleLength_le (by omega))
  have room := Propose.room U (by omega) (show 30≤n by omega)
  obtain ⟨t,ht,a,ea,pr⟩ := prepare_run U X Y tape s w sp hn hf hm hq input
  obtain ⟨K,B,batch⟩ := pr.batches
  have len := (pr.registers 34 (by decide) (by decide)).trans input.count
  obtain ⟨u,hu,z,ez,sz',fz,built⟩ :=
    Propose.build_run U X Y (dropTape tape t) (by omega) (by omega) sz pr.base len pr.links
      B batch pr.bits hp hq' pr.fitsP pr.fitsQ
  have low (j) (hj : j<10*n^5) := fz j (Or.inl hj)
  have b' := batch_move room sz hq batch (sz' _ (by decide)) low
  obtain ⟨_,_,mid,big,high,_⟩ := room
  refine ⟨t+u,?_,z,.seq ea ez,⟨(sz' _ (by decide)).trans pr.base.1,
    (sz' _ (by decide)).trans pr.base.2.1,(sz' _ (by decide)).trans pr.base.2.2⟩,
    fun j hj ne => (sz' j (by omega)).trans (pr.registers _ hj ne),?_,?_,?_,K,B,b',built⟩
  · have := rows_mul large hm
    have := sp.small
    rw [Nat.mul_assoc 100 M] at hu
    omega
  · intro j hj lo
    exact (fz _ (by omega)).trans (pr.frame _ hj (by omega))
  · intro i;rw [low _ (by omega)];exact pr.fitsP _
  · intro i;rw [low _ (by omega)];exact pr.fitsQ _

end XYSort.RAM.Request
end

-- Solutions.GapMarkData
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
theorem local_gap [NeZero K] (k : Fin K)
    (bad : ¬FreshBatch (Auxiliary.relation B.auxEdges k.val) (B.auxEdges k.val))
    (j : Fin M) (hj : j∉B.retainedGaps)
    (ne : j≠B.occ k (Auxiliary.first B.auxEdges bad)) : B.expr k (.inr j)=0 := by
  have zero := Forest.untouched (Auxiliary.lhs B.auxEdges) (Auxiliary.rhs B.auxEdges)
    (Auxiliary.label B.gapUnit Batches.freshVar) (.inr j) (lightR n*k.val)
    (by
      intro t ht taken
      have mem : t∈B.auxKept K := (Forest.mem_kept _ _ _).mpr
        ⟨ht.trans_le (Nat.mul_le_mul_left (lightR n) k.isLt.le),taken⟩
      have diff : j≠B.edgeTime t := fun e => hj (e.symm ▸ mem_image_of_mem _ mem)
      unfold Batches.edgeTime at diff
      simp [Auxiliary.label,Batches.gapUnit,Batches.freshVar,Batches.unit,diff])
  simp [Batches.expr,Auxiliary.expression,bad,Batches.gapUnit,Batches.unit,
    Batches.batch_val,ne,zero]

theorem report_exists (out : Batch.Out s B) (choice : Propose.Chosen B D)
    (hm : M≤n^2) : ∃ ξ, ∀ z, Aux.Prepared z B D T hp → Report z tag P Q D ξ := by
  have one (i : Fin M) : ∃ G : Finset (Fin M), ∀ s, Aux.Prepared s B D T hp →
      ((LightAt tag P Q (lightR n) i ∧ G=∅) ∨ (¬LightAt tag P Q (lightR n) i ∧
        Consult s n (Batch.key tag P Q (i,D.b i,D.c i)) G)) ∧ G.card≤1 ∧
        (¬LightAt tag P Q (lightR n) i → ∀ j, j∉D.G → j∉G → D.e i (.inr j)=0) := by
    by_cases hl : LightAt tag P Q (lightR n) i
    · exact ⟨∅,fun _ _ => ⟨.inl ⟨hl,rfl⟩,by simp,fun e => (e hl).elim⟩⟩
    obtain ⟨j,_⟩ := ((out.mark i).resolve_left (fun h => hl h.1)).2
    let : NeZero K := ⟨by have := j.isLt;omega⟩
    obtain ⟨_,hg,pick,he,_,_,_,ok⟩ := choice.2
    let k := pick i
    have le := (Nat.le_mul_of_pos_right K (NeZero.pos (lightR n))).trans out.work
    have hlt := k.isLt.trans_le (le.trans (by omega : 4*M≤4*n^2))
    have key : Batch.label B k=Batch.key tag P Q (i,D.b i,D.c i) := (ok i hl).2
    rw [←key,hg,he,Function.comp_apply]
    by_cases bad : FreshBatch (Auxiliary.relation B.auxEdges k.val) (B.auxEdges k.val)
    · refine ⟨∅,fun _ prep => ⟨.inr ⟨hl,k.val,hlt,prep.out.lookup _,.inl ⟨?_,rfl⟩⟩,by simp,?_⟩⟩
      · simpa only [Aux.witness,dif_pos bad] using prep.built.2.2.mark _ k.isLt
      intro _ j _ _
      change B.expr k (.inr j)=0
      simp [Batches.expr,Auxiliary.expression,bad,Batches.freshVar,Batches.unit]
    let w := Auxiliary.first B.auxEdges bad
    refine ⟨{B.occ k w},fun _ prep => ⟨.inr ⟨hl,k.val,hlt,prep.out.lookup _,.inr ⟨w,B.occ k w,?_,
      prep.out.keys _,prep.out.occs _ _,rfl⟩⟩,by simp,?_⟩⟩
    · simpa only [Aux.witness,dif_neg bad] using prep.built.2.2.mark _ k.isLt
    intro _ j hj ne;exact local_gap k bad j hj (by simpa using ne)
  choose ξ h using one
  refine ⟨ξ,fun z prep => ?_⟩
  exact ⟨prep.ready.1,prep.ready.2.1,fun i => (h i z prep).1,fun i => (h i z prep).2.1,
    fun i => (h i z prep).2.2⟩

end XYSort.RAM.Gap.Highlight
end

-- Solutions.RecoverySpace
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
noncomputable def permute (D : HeavyData n M K) (T : RoundTape n) :=
  (orderedSrc D T).trans (sources D T).equivFin

theorem matrix_eq (i : Fin M) (j : Fin (sources D T).card) :
    matrixRows tag P Q D T hp i j = inputs tag P Q D T hp i (permute D T j) := by
  have eq : coordOf (sources D T) (permute D T j)=(orderedSrc D T j).val := by
    simp [coordOf,permute]
  rw [inputs,Cross.compactInputs,eq]
  rfl

theorem reorder {g : Fin M → Fin q → ℤ} (basis : PivotBasis (ratRows g) good J α)
    (σ : Fin q ≃ Fin q) :
    PivotBasis (ratRows (fun i j => g i (σ j))) good J α := by
  let f := (LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap
  have inj : Function.Injective f := (LinearEquiv.funCongrLeft ℚ ℚ σ).injective
  change PivotBasis (f ∘ ratRows g) good J α
  refine ⟨basis.subset,?_,basis.size,?_,basis.causal,?_,?_⟩
  · exact basis.independent.map' f (LinearMap.ker_eq_bot.mpr inj)
  · intro t ht
    rw [basis.greedy t ht,Function.comp_apply,Set.image_comp,Submodule.span_image f,Submodule.mem_map]
    exact not_congr ⟨fun h => ⟨_,h,rfl⟩,fun ⟨y,hy,eq⟩ => (inj eq) ▸ hy⟩
  · intro t ht
    simpa only [Function.comp_apply,map_sum,map_smul] using congrArg f (basis.expansion t ht)
  · intro x
    obtain ⟨u,hu⟩ := basis.realize x
    refine ⟨u ∘ σ,fun i hi => ?_⟩
    exact (σ.sum_comp (fun j => ratRows g i j * u j)).trans (hu _ hi)

theorem select_basis (main : ForestAt s tag P Q T D hp) :
    ∃ J α, Selection tag P Q D T hp J α := by
  obtain ⟨J,α,h⟩ := chronological_pivots (ratRows (inputs tag P Q D T hp)) (goodRows tag P Q D T hp)
  refine ⟨J,α,main.2.2.2.2,h,?_⟩
  have eq : matrixRows tag P Q D T hp = fun i j => inputs tag P Q D T hp i (permute D T j) :=
    funext fun i => funext (matrix_eq i)
  rw [eq];exact reorder h _

theorem Selection.bound (h : Selection tag P Q D T hp J α) (i : Fin M)
    (hi : i∈goodRows tag P Q D T hp) (j : Fin (sources D T).card) :
    (matrixRows tag P Q D T hp i j).natAbs ≤ n^4 := by
  rw [matrix_eq]
  exact (single_le_sum (f:=fun j => (inputs tag P Q D T hp i j).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ _)).trans ((Nat.le_add_right _ _).trans (h.system.mass i hi))

end XYSort.RAM.Request
end

-- Solutions.RecoveryTime
section
namespace XYSort.Cross
open Filter Finset PrefixHash
private theorem root_twentyfourth {n p : ℕ} (hn : 16777216 ≤ n) (hp : 48 ≤ p) :
    rootCeil n p ^ 24 ≤ n := by
  have ht := (rootCeil_bounds (by omega : 16 ≤ n) (by omega : 8 ≤ p)).2.2.1
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 24).trans hn
  have e : 2 ≤ rootCeil n p - 1 := by omega
  calc
    _ ≤ (2*(rootCeil n p - 1))^24 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^24 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
    _ = (rootCeil n p - 1)^48 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans ht.le

/-- The retained source count keeps the cubic update cost quadratic in n. -/
theorem source_cube : ∀ᶠ n : ℕ in atTop, (sourceLimit n)^3 ≤ n^2 := by
  filter_upwards [eventually_ge_atTop 16777216, eventually_polylog (320^12*4^6) 24 (by positivity),
    eventually_polylog (32^6) 6 (by positivity)] with n hn hp hs
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl : Nat.log 2 (4*n) ≤ 2*ell n := (Nat.log_le_clog 2 (4*n)).trans (by omega)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount; omega
  obtain ⟨hr1, _, hr2⟩ := lightR_range (show 0 < n by omega)
  have vol : (2*volumeLimit n)^3 ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    unfold volumeLimit
    calc
      _ ≤ ((2*(32*(5*ell n)*ell n*lightR n*(Hpar n)^2))^3)^4 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))))) _) _
      _ = (320^12*(ell n)^24)*((lightR n)^2)^6*(Hpar n)^24 := by ring
      _ ≤ (320^12*(ell n)^24)*(4*n)^6*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 _))
          (root_twentyfourth hn (by decide : 48 ≤ 1000))
      _ = ((320^12*4^6)*(ell n)^24)*n^7 := by ring
      _ ≤ n*n^7 := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  let t := 8*n*Nat.log 2 (4*n) / lightR n
  have big : (2*t)^3 ≤ n^2 := by
    have ht : t*lightR n ≤ 8*n*(2*ell n) :=
      (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ hl)
    have hpos : 0 < lightR n := Nat.succ_pos _
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (lightR n)^6)
    calc
      _ = (2*(t*lightR n))^6 := by ring
      _ ≤ (2*(8*n*(2*ell n)))^6 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _
      _ = (32^6*(ell n)^6)*n^6 := by ring
      _ ≤ n*n^6 := Nat.mul_le_mul_right _ hs
      _ = n^4*n^3 := by ring
      _ ≤ n^4*((lightR n)^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr1 _)
      _ = _ := by ring
  change (volumeLimit n + t)^3 ≤ _
  rcases le_total (volumeLimit n) t with h | h
  · exact (Nat.pow_le_pow_left (by omega : volumeLimit n + t ≤ 2*t) _).trans big
  · exact (Nat.pow_le_pow_left (by omega : volumeLimit n + t ≤ 2*volumeLimit n) _).trans vol

end XYSort.Cross
namespace XYSort.RAM.PJ
end XYSort.RAM.PJ
end

-- Solutions.LightConditional
section
namespace XYSort.RAM.Request
open Cross Signed Finset Filter
open scoped Classical
theorem conditional {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {a b : ℝ} (p : X → Y → Prop) (B : Finset X) (hb : 0≤b)
    (prob : (B.card:ℝ) / Fintype.card X ≤ a)
    (cont : ∀ x ∉ B, ∃ E : Finset Y,
      (E.card:ℝ) / Fintype.card Y ≤ b ∧ ∀ y ∉ E, p x y) :
    ∃ A : Finset (X × Y), (A.card:ℝ) / Fintype.card (X × Y) ≤ a+b ∧
      ∀ x y, (x,y) ∉ A → p x y := by
  have all (x : X) : ∃ E : Finset Y,
      (E.card:ℝ) / Fintype.card Y ≤ b ∧ (x ∉ B → ∀ y ∉ E, p x y) := by
    by_cases h : x ∈ B
    · exact ⟨∅,by simpa using hb,fun h' => (h' h).elim⟩
    obtain ⟨E,bd,go⟩ := cont _ h
    exact ⟨E,bd,fun _ => go⟩
  choose E small ok using all
  let A := univ.biUnion fun x => ({x} : Finset X) ×ˢ E x
  have px : 0<(Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have py : 0<(Fintype.card Y:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cap : (A.card:ℝ) ≤ (Fintype.card X:ℝ) * (b*Fintype.card Y) := calc
    _ ≤ ((∑ x : X, (({x} : Finset X) ×ˢ E x).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ x : X, ((E x).card:ℝ) := by simp
    _ ≤ ∑ _x : X, b*(Fintype.card Y:ℝ) :=
      sum_le_sum fun x _ => (div_le_iff₀ py).mp (small x)
    _ = _ := by simp
  refine ⟨(B ×ˢ univ) ∪ A,?_,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    apply (div_le_iff₀ (mul_pos px py)).mpr
    have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (B ×ˢ (univ : Finset Y)) A)
    rw [Nat.cast_add,card_product,card_univ,Nat.cast_mul] at h
    apply h.trans
    apply (add_le_add (mul_le_mul_of_nonneg_right ((div_le_iff₀ px).mp prob) py.le) cap).trans
    exact le_of_eq (by ring)
  · intro x y h
    exact ok x (fun hx => h (mem_union_left _ (mem_product.mpr ⟨hx,mem_univ _⟩))) y
      (fun hy => h (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,hy⟩⟩)))

theorem conditional_words :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Program) (hs : count n * (2*n) ≤ n^2) (M : ℕ)
      (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i=tag j → P i=P j → i=j) → (∀ i j, tag i=tag j → Q i=Q j → i=j) →
      ∀ (e : ℕ) (post : RoundTape n → Words U n (spare n) → Prop),
      (∀ T, Useful tag P Q T → ∃ E : Finset (Words U n (spare n)),
        (E.card:ℝ) / Fintype.card (Words U n (spare n)) ≤ (e:ℝ)/(n:ℝ)^5 ∧ ∀ v ∉ E, post T v) →
      ∃ bad : Finset (Words U n (n^2)),
        (bad.card:ℝ) / Fintype.card (Words U n (n^2)) ≤ ((e+3:ℕ):ℝ)/(n:ℝ)^5 ∧
        ∀ w ∉ bad, Useful tag P Q (drawn (U:=U) hs w) ∧ post (drawn (U:=U) hs w) (tail U w) := by
  filter_upwards [mixed_light,Gap.matching_bound_eventual,eventually_ge_atTop 16,
    eventually_polylog 20 2 (by decide)] with n light hq hn budget
  intro U hs M tag P Q hp hq' e post cont
  let _ : NeZero (radix U n) := ⟨(radix_pos U n).ne'⟩
  obtain ⟨B,prob,good⟩ := light M _ hq tag P Q hp hq'
  obtain ⟨A,cap,go⟩ := conditional (b:=(e:ℝ)/(n:ℝ)^5) (fun T v => Useful tag P Q T ∧ post T v)
    B (by positivity) prob (by
      intro T ht
      obtain ⟨E,bd,ok⟩ := cont _ (good _ ht)
      exact ⟨E,bd,fun y hy => ⟨good _ ht,ok _ hy⟩⟩)
  refine ⟨univ.filter fun w : Words U n (n^2) => (drawn (U:=U) hs w,tail U w) ∈ A,?_,?_⟩
  · apply (joint U hn hs (fits_half hn budget) A).trans_le
    apply cap.trans
    have n1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    have le : 3/(n:ℝ)^9 ≤ 3/(n:ℝ)^5 := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ n1 (by decide))
    push_cast
    rw [add_div,add_comm ((e:ℝ)/(n:ℝ)^5)]
    exact add_le_add_left le _
  · intro w hw
    exact go _ _ (fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩))

end XYSort.RAM.Request
end

-- Solutions.BlockDrawJoint
section
namespace XYSort.RAM.BlockDraw
open Finset
open scoped Classical
variable {n : ℕ}
theorem joint (U : Program) (B : Finset (Words U n (middle n) × Coins U n)) :
    ((univ.filter fun v : Words U n (Request.spare n) => (prior U v,suffix U v) ∈ B).card : ℝ) /
      Fintype.card (Words U n (Request.spare n)) =
      (B.card:ℝ) / Fintype.card (Words U n (middle n) × Coins U n) := by
  apply joint_slots (radix_pos U n) (midSlot n) (lastSlot n)
  · intro i j d; have h := congrArg Fin.val d; exact Fin.ext h
  · intro i j d;exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val d))
  · intro i j d
    have eq : i.val=middle n+j.val := congrArg Fin.val d
    omega

theorem conditional (U : Program) {a b : ℝ}
    (post : Words U n (middle n) → Coins U n → Prop)
    (B : Finset (Words U n (middle n))) (hb : 0≤b)
    (prob : (B.card:ℝ) / Fintype.card (Words U n (middle n)) ≤ a)
    (cont : ∀ x ∉ B, ∃ E : Finset (Coins U n),
      (E.card:ℝ) / Fintype.card (Coins U n) ≤ b ∧ ∀ y ∉ E, post x y) :
    ∃ A : Finset (Words U n (Request.spare n)),
      (A.card:ℝ) / Fintype.card (Words U n (Request.spare n)) ≤ a+b ∧
      ∀ v ∉ A, post (prior U v) (suffix U v) := by
  let _ : NeZero (radix U n) := ⟨(radix_pos U n).ne'⟩
  obtain ⟨A,p,ok⟩ := Request.conditional post B hb prob cont
  exact ⟨univ.filter fun v => (prior U v,suffix U v) ∈ A,(joint U A).trans_le p,
    fun v h => ok _ _ (fun d => h (mem_filter.mpr ⟨mem_univ _,d⟩))⟩

end XYSort.RAM.BlockDraw
end

-- Solutions.Recovered
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem findPivots_safe : ClockSafe findPivots :=
  Bool.and_eq_true_iff.mpr ⟨by rfl,PJ.recovery_safe forward_safe reverse_safe⟩

theorem findPivots_det : ClockDeterministic findPivots :=
  Bool.and_eq_true_iff.mpr ⟨by rfl,PJ.recovery_det forward_det reverse_det⟩

end XYSort.RAM.Request
end

-- Solutions.RecoveryRun
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem pivotSlot_injective (hn : 200≤n) : Function.Injective (pivotSlot hn) :=
  fun _ _ h => Fin.ext (congrArg (fun x : Fin (BlockDraw.middle n) => x.val) h)

end XYSort.RAM.Request
end

-- Solutions.FixedSystem
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed Finset Filter
variable {n M : ℕ} {U : Program} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {T : RoundTape n}
/-- Fix the labelled forest before drawing any words for the pivot
computation. No union bound over possible system descriptions is needed. -/
theorem fixed_system {ε : ℝ} (positive : 0 ≤ ε)
    {G : Words U n (spare n) → Data → Prop}
    (go : ∀ (K : ℕ) (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K) (hn : 0<n),
      Propose.Chosen B D → HeavyOK tag P Q (lightR n) D →
      (∃ s, Batch.Out s B ∧ Propose.Ready s tag P Q D T ∧ ForestAt s tag P Q T D hn) →
      ∃ bad : Finset (Words U n (spare n)),
        (bad.card:ℝ)/Fintype.card (Words U n (spare n)) ≤ ε ∧
        ∀ v ∉ bad, ∀ s, SystemInput U s v tag P Q T → Batch.Out s B →
          Propose.Ready s tag P Q D T → ForestAt s tag P Q T D hn → G v s) :
    ∃ bad : Finset (Words U n (spare n)),
      (bad.card:ℝ)/Fintype.card (Words U n (spare n)) ≤ ε ∧
      ∀ v ∉ bad, ∀ s, SystemInput U s v tag P Q T → G v s := by
  classical
  by_cases data : ∃ w s, SystemInput U s w tag P Q T
  · obtain ⟨w,a,hw⟩ := data
    obtain ⟨K,B,D,hn,out,locked,hD,ready,sys⟩ := hw.canonical
    obtain ⟨bad,prob,solve⟩ := go K B D hn locked.chosen hD ⟨a,out,ready,sys⟩
    refine ⟨bad,prob,?_⟩
    intro v hv s h
    obtain ⟨k,B',D',_,out',lock',_,ready',sys'⟩ := h.canonical
    have eq : K=k := out.number.trans out'.number.symm
    subst k
    obtain rfl := out.ext out'
    obtain rfl := locked.unique lock'
    exact solve v hv s h out' ready' sys'
  · exact ⟨∅,by simpa using positive,fun w _ s h => False.elim (data ⟨w,s,h⟩)⟩

end XYSort.RAM.Request
end

-- Solutions.LightReductionRAM
section
namespace XYSort.RAM.Request
open MS Endpt Gap Signed Filter Finset
set_option exponentiation.threshold 1100
variable {n M K : ℕ} {U : Program} {s v z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def BuildsSystems (pass : Cmd) : Prop :=
  ClockSafe pass ∧ ClockDeterministic pass ∧
  ∀ {n M : ℕ} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (w : Words U n (n^2)) (sp : Space U n), 2^1000≤n → 70≤U.factor →
    M≤sampleLength n → matchingCount n≤n → RowInput U s w tag P Q →
    (∀ i j, tag i=tag j → P i=P j → i=j) → (∀ i j, tag i=tag j → Q i=Q j → i=j) →
    Useful tag P Q (drawn (U:=U) sp.fit w) →
    ∃ t ≤ 12000*n^2, ∃ z, Exec U X Y tape pass s t z ∧
      (∀ j < sampleLength n, z.mem (1+4*n^2+j)=s.mem (1+4*n^2+j)) ∧
      SystemInput U z (tail U w) tag P Q (drawn (U:=U) sp.fit w)

set_option maxHeartbeats 1200000 in
theorem of_pass {pass body : Cmd} {d f e : ℕ} (h : BuildsSystems pass)
    (solver : FitsSystems body d f e) :
    FitsRows (.seq pass body) (12000+d) (max 70 f) (e+3) := by
  obtain ⟨ps,pd,build⟩ := h
  obtain ⟨safe,det,solve⟩ := solver
  refine ⟨Bool.and_eq_true_iff.mpr ⟨ps,safe⟩,Bool.and_eq_true_iff.mpr ⟨pd,det⟩,?_⟩
  filter_upwards [solve,conditional_words,matching_bound_eventual,eventually_ge_atTop 32,
    eventually_ge_atTop (2^1000),eventually_polylog 10 2 (by decide)] with n go prob q hn large budget'
  intro U hf M hm tag P Q hp hq X Y ε perturb a pos mono
  have fac : 70≤U.factor := by omega
  have sp := space_of hn fac budget'
  let post := fun (T : RoundTape n) (v : Words U n (spare n)) =>
    ∀ z, SystemInput U z v tag P Q T → ∀ t : ℕ → Fin (radix U n),
    ∃ u ≤ d*budget n, ∃ y, Exec U X Y t body z u y ∧ ∃ A B, RowOutput P Q z y A B
  obtain ⟨bad,bd,ok⟩ := prob U sp.fit M tag P Q hp hq e post
    (go U (by omega) M hm tag P Q hp hq X Y ε perturb pos mono)
  refine ⟨bad,bd,?_⟩
  intro w hw s input tape
  obtain ⟨useful,run⟩ := ok w hw
  obtain ⟨t,ht,z,ez,sample,hz⟩ := build U X Y tape s w sp large fac hm q input hp hq useful
  obtain ⟨u,hu,y,ey,A,B,out⟩ := run z hz (dropTape tape t)
  refine ⟨t+u,?_,y,.seq ez ey,A,B,{ out with sample := ?_ }⟩
  · have room : n^2≤budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [Nat.add_mul]
    omega
  · exact fun j hj => (out.sample j hj).trans (sample j hj)

end XYSort.RAM.Request
end

-- Solutions.MarkQuery
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS Forest
variable {n t : ℕ} {s z : Data} {l r : ℕ → Vertex n} {I : Type}
  {lab : ℕ → I → ℤ} {u v x y : Vertex n}
def probe (a b : ℕ) := Cmd.seq (straight [.bin 21 .add a 9,.bin 22 .add b 9])
  (.seq UF.test (.ifLE 2 9 .skip (.const 24 1)))

def probes := Cmd.seq (probe 11 12) (.seq (probe 13 14) (.seq (probe 15 16) (probe 17 18)))

def Freeze (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<2 ∨ 7<j ∧ j<21 ∨ 24<j → z.reg j=s.reg j

theorem Freeze.trans {a : Data} (h : Freeze s z) (g : Freeze z a) : Freeze s a :=
  ⟨g.1.trans h.1,fun j hj => (g.2 j hj).trans (h.2 j hj)⟩

theorem Freeze.base (h : Freeze s z) (b : Base n s) : Base n z :=
  ⟨(h.2 _ (by decide)).trans b.1,(h.2 _ (by decide)).trans b.2.1,
    (h.2 _ (by decide)).trans b.2.2⟩

abbrev StateAt (s : Data) (l r : ℕ → Vertex n) (lab : ℕ → I → ℤ) (t : ℕ) :=
  UF.AtTime s (13*n^5) (enc n) l r lab t

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem probe_run {a b : ℕ} (hb : b < 21) (base : Base n s) (hr : Room n (radix A n))
    (state : StateAt s l r lab t) (addr : s.reg 20=13*n^5)
    (pa : s.reg a=(enc n u).val) (pb : s.reg b=(enc n v).val) :
    ∃ k ≤ 20*ell n+58, ∃ z, Exec A X Y tape (probe a b) s k z ∧ Freeze s z ∧
      (s.reg 24≤1 → z.reg 24≤1) ∧ (z.reg 24=0 ↔ s.reg 24=0 ∧ Connected l r t u v) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hr
  let ops : List Prim := [.bin 21 .add a 9,.bin 22 .add b 9]
  let y := calculate A X Y tape s ops
  have ey : Exec A X Y tape (straight ops) s 2 y := straight_exec A X Y ops tape s
  have fy : Freeze s y := by
    refine ⟨rfl,fun j hj => ?_⟩
    simp only [y,ops,calculate,Prim.eval,Data.write,show j≠21 by omega,show j≠22 by omega,if_false]
  have h : y.reg 21=(enc n u).val ∧ y.reg 22=(enc n v).val := by
    have fit (x : Vertex n) := (enc n x).isLt.trans (by omega : 4*n<radix A n)
    simp (config:={decide:=true}) only [y,ops,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      show b≠21 by omega,pa,pb,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (fit u),Nat.mod_eq_of_lt (fit v),and_self]
  have st := state.move (z:=y) (fun _ _ _ => rfl)
  obtain ⟨k,hk,w,ew,mw,sw,hit,_⟩ := st.query A X Y (dropTape tape 2) le_rfl (by omega)
    (fy.base base) u v addr h.1 h.2
  have fw : Freeze s w := fy.trans ⟨mw,fun j hj => sw _ (by omega)⟩
  have zero := (fw.base base).2.2
  have acc : w.reg 24=s.reg 24 := sw _ (by decide)
  by_cases he : w.reg 2=0
  · refine ⟨2+(k+1),by omega,w,.seq ey (.seq ew (.ifTrue (by omega) .skip)),fw,fun h => acc.trans_le h,?_⟩
    rw [acc];exact ⟨fun g => ⟨g,hit.mp he⟩,And.left⟩
  · let z := w.write (radix A n) 24 1
    have ez : Exec A X Y (dropTape (dropTape tape 2) (k+1)) (.const 24 1) w 1 z := .prim _
    refine ⟨2+(k+3),by omega,z,.seq ey (.seq ew (.ifFalse (by omega) (.prim _))),?_,?_,?_⟩
    · exact fw.trans ⟨rfl,fun j hj => if_neg (by omega)⟩
    · exact fun _ => le_of_eq (Nat.mod_eq_of_lt (by omega))
    · have one : z.reg 24=1 := Nat.mod_eq_of_lt (by omega)
      simp [one,←hit,he]

set_option maxHeartbeats 1000000 in
theorem probes_run (base : Base n s) (hr : Room n (radix A n))
    (state : StateAt s l r lab t) (addr : s.reg 20=13*n^5) (acc : s.reg 24=0)
    (out : Output s u v x y) :
    ∃ k ≤ 80*ell n+232, ∃ z, Exec A X Y tape probes s k z ∧ Freeze s z ∧
      z.reg 24≤1 ∧ (z.reg 24=0 ↔ paired l r opp t x y ∧ paired l r opp t u v) := by
  obtain ⟨p,q,g,h,a,b,c,d⟩ := out
  have move {z : Data} (k : Freeze s z) := And.intro (k.base base)
    (And.intro (state.move (z:=z) (fun j _ _ => congrFun k.1 j))
      ((k.2 20 (by decide)).trans addr))
  obtain ⟨t₁,c₁,v₁,e₁,k₁,vle₁,h₁⟩ := probe_run A X Y tape (by decide) base hr state addr p q
  obtain ⟨b₁,s₁,a₁⟩ := move k₁
  obtain ⟨t₂,c₂,v₂,e₂,k₂,vle₂,h₂⟩ := probe_run A X Y (dropTape tape t₁) (by decide) b₁ hr s₁ a₁
    ((k₁.2 _ (by decide)).trans g) ((k₁.2 _ (by decide)).trans h)
  have k₂' := k₁.trans k₂
  obtain ⟨b₂,s₂,a₂⟩ := move k₂'
  obtain ⟨t₃,c₃,v₃,e₃,k₃,vle₃,h₃⟩ := probe_run A X Y (dropTape (dropTape tape t₁) t₂) (by decide) b₂ hr s₂ a₂
    ((k₂'.2 _ (by decide)).trans a) ((k₂'.2 _ (by decide)).trans b)
  have k₃' := k₂'.trans k₃
  obtain ⟨b₃,s₃,a₃⟩ := move k₃'
  obtain ⟨t₄,c₄,v₄,e₄,k₄,vle₄,h₄⟩ := probe_run A X Y
    (dropTape (dropTape (dropTape tape t₁) t₂) t₃) (by decide) b₃ hr s₃ a₃
    ((k₃'.2 _ (by decide)).trans c) ((k₃'.2 _ (by decide)).trans d)
  refine ⟨t₁+(t₂+(t₃+t₄)),by omega,v₄,.seq e₁ (.seq e₂ (.seq e₃ e₄)),k₃'.trans k₄,
    vle₄ (vle₃ (vle₂ (vle₁ (by omega)))),?_⟩
  rw [h₄,h₃,h₂,h₁,acc]
  unfold paired
  exact ⟨fun ⟨⟨⟨⟨_,h1⟩,h2⟩,h3⟩,h4⟩ => ⟨⟨h3,h4⟩,h1,h2⟩,
    fun ⟨⟨h3,h4⟩,h1,h2⟩ => ⟨⟨⟨⟨rfl,h1⟩,h2⟩,h3⟩,h4⟩⟩

end XYSort.RAM.Gap.Propose
end

-- Solutions.MarkInsert
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M : ℕ} {s z : Data} {l r : ℕ → Vertex n} {I : Type} {lab : ℕ → I → ℤ}
def get (d : ℕ) : List Prim :=
  [.bin 3 .sub 36 1,.const 4 4,.bin 3 .mul 4 3,.const 4 d,.bin 23 .add 3 4,
   .bin 4 .mul 0 0,.bin 4 .mul 4 4,.bin 4 .mul 4 0,.const 5 10,.bin 4 .mul 5 4,
   .bin 3 .add 23 23,.bin 3 .add 4 3,.load 21 3,.bin 3 .add 3 1,.load 22 3]

def insertOne (d : ℕ) := Cmd.seq (straight (get d)) UF.insertEdge

def insertFour := Cmd.seq (insertOne 0) (.seq (insertOne 1) (.seq (insertOne 2) (insertOne 3)))

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
def Moved (n : ℕ) (s z : Data) :=
  (∀ j, j<2 ∨ j=9 ∨ j=20 ∨ 23<j → z.reg j=s.reg j) ∧
    Frame s z (13*n^5) (4*(4*n))

theorem Moved.trans {a : Data} (h : Moved n s z) (k : Moved n z a) :
    Moved n s a := ⟨fun j hj => (k.1 j hj).trans (h.1 j hj),
      fun j hj => (k.2 j hj).trans (h.2 j hj)⟩

set_option maxHeartbeats 800000 in
theorem get_run (base : Base n s) (hr : Room n (radix A n)) (hm : M≤n^2)
    (i : Fin M) (idx : s.reg 36=1+i.val) (arr : UF.Pairs s (10*n^5) (enc n) l r (4*M))
    (d : ℕ) (hd : d<4) :
    let k := 4*i.val+d
    ∃ z, Exec A X Y tape (straight (get d)) s 15 z ∧ Moved n s z ∧ z.mem=s.mem ∧
      z.reg 21=(enc n (l k)).val ∧ z.reg 22=(enc n (r k)).val ∧ z.reg 23=k := by
  intro k
  have hi := i.isLt
  have hk : k<4*M := by unfold k; omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hr
  have sub : (1+i.val+radix A n-1)%radix A n=i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have f2 : n^2<radix A n := by omega
  have f4 : n^4<radix A n := by omega
  have f5 : n^5<radix A n := by omega
  have f4' : 4<radix A n := by omega
  have f10 : 10<radix A n := by omega
  have f10' : 10*n^5<radix A n := by omega
  have fj : 4*i.val<radix A n := by omega
  have fd : d<radix A n := by omega
  have fk : k<radix A n := by omega
  have dbl : k+k<radix A n := by omega
  have addr : 10*n^5+(k+k)<radix A n := by omega
  have addr' : 10*n^5+(k+k)+1<radix A n := by omega
  have xl := (enc n (l k)).isLt.trans (by omega : 4*n<radix A n)
  have xr := (enc n (r k)).isLt.trans (by omega : 4*n<radix A n)
  have h := arr k hk
  rw [two_mul] at h
  refine ⟨_,straight_exec A X Y (get d) tape s,⟨?_,fun _ _ => rfl⟩,rfl,?_⟩
  · intro j hj
    simp only [get,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
      show j≠21 by omega,show j≠22 by omega,show j≠23 by omega,if_false]
  have eq : 4*i.val+d=k := rfl
  simp (config:={decide:=true}) only [get,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    base.1,base.2.1,idx,sub,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,
    Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f4',
    Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f10',Nat.mod_eq_of_lt fj,Nat.mod_eq_of_lt fd,eq,
    Nat.mod_eq_of_lt fk,Nat.mod_eq_of_lt dbl,Nat.mod_eq_of_lt addr,Nat.mod_eq_of_lt addr',
    h.1,h.2,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt xr,and_self]

theorem insert_run (base : Base n s) (hr : Room n (radix A n)) (hm : M≤n^2)
    (i : Fin M) (idx : s.reg 36=1+i.val) (arr : UF.Pairs s (10*n^5) (enc n) l r (4*M))
    (ptr : s.reg 20=13*n^5) (d : ℕ) (hd : d<4) (state : StateAt s l r lab (4*i.val+d)) :
    ∃ u ≤ 20*ell n+89, ∃ z, Exec A X Y tape (insertOne d) s u z ∧ Moved n s z ∧
      StateAt z l r lab (4*i.val+d+1) := by
  obtain ⟨v,ev,fv,mv,x,y,k⟩ := get_run A X Y tape base hr hm i idx arr d hd
  have bv : Base n v := ⟨(fv.1 _ (by decide)).trans base.1,(fv.1 _ (by decide)).trans base.2.1,
    (fv.1 _ (by decide)).trans base.2.2⟩
  have sv := state.move (z:=v) (fun _ _ _ => congrFun mv _)
  obtain ⟨_,_,_,_,_,_⟩ := hr
  obtain ⟨u,hu,z,ez,kz,_,mz,_,st⟩ := sv.step A X Y (dropTape tape 15) le_rfl (by omega) bv
    ((fv.1 _ (by decide)).trans ptr) x y k
  exact ⟨15+u,by omega,z,.seq ev ez,fv.trans ⟨fun j hj => kz _ (by omega),mz⟩,st⟩

set_option maxHeartbeats 1000000 in
theorem insertFour_run (base : Base n s) (hr : Room n (radix A n)) (hm : M≤n^2)
    (i : Fin M) (idx : s.reg 36=1+i.val) (arr : UF.Pairs s (10*n^5) (enc n) l r (4*M))
    (ptr : s.reg 20=13*n^5) (state : StateAt s l r lab (4*i.val)) :
    ∃ u ≤ 80*ell n+356, ∃ z, Exec A X Y tape insertFour s u z ∧ Moved n s z ∧
      StateAt z l r lab (4*i.val+4) := by
  have step {z : Data} (h : Moved n s z) :
      Base n z ∧ z.reg 36=1+i.val ∧ UF.Pairs z (10*n^5) (enc n) l r (4*M) ∧ z.reg 20=13*n^5 := by
    refine ⟨⟨(h.1 _ (by decide)).trans base.1,(h.1 _ (by decide)).trans base.2.1,
      (h.1 _ (by decide)).trans base.2.2⟩,(h.1 _ (by decide)).trans idx,?_,(h.1 _ (by decide)).trans ptr⟩
    intro j hj
    obtain ⟨_,_,_,_,_,_⟩ := hr
    rw [h.2 _ (Or.inl (by omega)),h.2 _ (Or.inl (by omega))]
    exact arr j hj
  obtain ⟨t₁,h₁,v₁,e₁,m₁,s₁⟩ := insert_run A X Y tape base hr hm i idx arr ptr 0 (by decide) state
  obtain ⟨b₁,i₁,a₁,p₁⟩ := step m₁
  obtain ⟨t₂,h₂,v₂,e₂,m₂,s₂⟩ := insert_run A X Y (dropTape tape t₁) b₁ hr hm i i₁ a₁ p₁ 1 (by decide) s₁
  have m₂' := m₁.trans m₂
  obtain ⟨b₂,i₂,a₂,p₂⟩ := step m₂'
  obtain ⟨t₃,h₃,v₃,e₃,m₃,s₃⟩ := insert_run A X Y (dropTape (dropTape tape t₁) t₂)
    b₂ hr hm i i₂ a₂ p₂ 2 (by decide) s₂
  have m₃' := m₂'.trans m₃
  obtain ⟨b₃,i₃,a₃,p₃⟩ := step m₃'
  obtain ⟨t₄,h₄,v₄,e₄,m₄,s₄⟩ := insert_run A X Y (dropTape (dropTape (dropTape tape t₁) t₂) t₃)
    b₃ hr hm i i₃ a₃ p₃ 3 (by decide) s₃
  exact ⟨t₁+(t₂+(t₃+t₄)),by omega,v₄,.seq e₁ (.seq e₂ (.seq e₃ e₄)),m₃'.trans m₄,s₄⟩

end XYSort.RAM.Gap.Propose
end

-- Solutions.MarkInspect
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M K : ℕ} {s : Data} {l r : ℕ → Vertex n} {I : Type}
  {lab : ℕ → I → ℤ} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {D : HeavyData n M K} {T : RoundTape n}
def beforeProbes : List Prim :=
  [.bin 19 .add 7 9,.bin 8 .mul 0 0,.bin 8 .mul 8 8,.bin 8 .mul 8 0,
   .const 24 13,.bin 20 .mul 24 8,.const 24 12,.bin 8 .mul 24 8,.bin 8 .add 8 2,.const 24 0]

def prepareProbes := Cmd.seq (straight setup) (.seq (.bin 2 .sub 36 1)
  (.seq (straight fetch) (.seq (writeFour (lightRef true true)) (straight beforeProbes))))

def record := Cmd.ifLE 19 9 (.store 8 24) (.store 8 9)

def inspect := Cmd.seq prepareProbes (.seq probes record)

def goodAt (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (l r : ℕ → Vertex n) (i : Fin M) :=
  ¬ LightAt tag P Q (lightR n) i ∨ LightPaired P Q l r i

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem before_run (base : Base n s) (hr : Room n (radix A n))
    (hm : M≤n^2) (i : Fin M) (idx : s.reg 2=i.val) (ctrl : Control s tag P Q D T i) :
    ∃ z, Exec A X Y tape (straight beforeProbes) s 10 z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 10<j ∧ j<19 ∨ 24<j → z.reg j=s.reg j) ∧
      z.reg 20=13*n^5 ∧ z.reg 24=0 ∧ z.reg 8=12*n^5+i.val ∧
      (z.reg 19=0 ↔ LightAt tag P Q (lightR n) i) := by
  obtain ⟨a,b,c,d,e,f⟩ := hr
  have hi := i.isLt
  have f2 : n^2<radix A n := by omega
  have f4 : n^4<radix A n := by omega
  have f5 : n^5<radix A n := by omega
  have f13 : 13<radix A n := by omega
  have f12 : 12<radix A n := by omega
  have f13' : 13*n^5<radix A n := by omega
  have f12' : 12*n^5<radix A n := by omega
  have fj : 12*n^5+i.val<radix A n := by omega
  have fh : s.reg 7<radix A n := by
    have := Batch.side_lt (D.b i) (D.c i)
    rcases ctrl.1 with h|h <;> omega
  refine ⟨_,straight_exec A X Y beforeProbes tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [beforeProbes,calculate,Prim.eval,Data.write,show j≠8 by omega,
      show j≠19 by omega,show j≠20 by omega,show j≠24 by omega,if_false]
  simp (config:={decide:=true}) only [beforeProbes,calculate,Prim.eval,Data.write,Op.eval,if_true,
    if_false,base.1,base.2.2,idx,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,
    Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f13,
    Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13',Nat.mod_eq_of_lt f12',Nat.mod_eq_of_lt fj,
    Nat.add_zero,Nat.mod_eq_of_lt fh,Nat.zero_mod,true_and]
  rcases ctrl.1 with ⟨yes,h⟩|⟨no,h⟩
  · exact iff_of_true h yes
  · exact iff_of_false (by omega) no

set_option maxHeartbeats 750000 in
theorem prepare_run (base : Base n s) (hr : Room n (radix A n))
    (hm : M≤n^2) (i : Fin M) (idx : s.reg 36=1+i.val)
    (ready : Ready s tag P Q D T)
    (fitsP : ∀ i : Fin M, s.mem (n^3+2*n^2+i.val) < radix A n)
    (fitsQ : ∀ i : Fin M, s.mem (n^3+3*n^2+i.val) < radix A n) :
    ∃ z, Exec A X Y tape prepareProbes s 59 z ∧ z.mem=s.mem ∧ Stable s z 31 ∧
      z.reg 20=13*n^5 ∧ z.reg 24=0 ∧ z.reg 8=12*n^5+i.val ∧
      (z.reg 19=0 ↔ LightAt tag P Q (lightR n) i) ∧
      Output z (true,false,(Q i).1) (true,true,(Q i).2)
        (false,false,(P i).1) (false,true,(P i).2) := by
  obtain ⟨u,eu,su,mu,ru⟩ := setup_run A X Y tape base hr
  let v := u.write (radix A n) 2 (u.reg 36 + radix A n - u.reg 1)
  let w := dropTape tape 20
  have ev : Exec A X Y w (.bin 2 .sub 36 1) u 1 v := .prim _
  have sv : Stable u v 21 := fun _ _ => if_neg (by omega)
  have mv : v.mem=s.mem := mu
  have vi : v.reg 2=i.val := by
    have h36 := (su 36 (by decide)).trans idx
    have hi := i.isLt
    obtain ⟨_,_,_,_,_,_⟩ := hr
    change (u.reg 36 + radix A n - u.reg 1)%radix A n=_
    rw [h36,ru.base.2.1,show 1+i.val+radix A n-1=i.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have rv := ready.move (z:=v) hr hm (fun _ _ => congrFun mv _)
  obtain ⟨a,ea,sa,ai,ma,ca,fa⟩ := fetch_run A X Y (dropTape w 1) (ru.move sv) hr hm i vi rv.1
    rv.2.1 rv.2.2 (by rw [mv]; exact fitsP) (by rw [mv];exact fitsQ)
  have lim : 4*n<radix A n := by obtain ⟨_,_,_,_,_,_⟩ := hr;omega
  let d := lightRef true true
  obtain ⟨b,eb,⟨sb,mb⟩,out⟩ := emit_run A X Y (dropTape (dropTape w 1) 20) fa lim
    d.1 d.2.1 d.2.2.1 d.2.2.2
  have rb := ((ru.move sv).move sa).move (z:=b) (fun j hj => sb _ (by omega))
  have cb : Control b tag P Q D T i := by
    unfold Control;rw [sb 7 (by decide),sb 8 (by decide),sb 10 (by decide)];exact ca
  obtain ⟨z,ez,mz,sz,ptr,acc,mem,mark⟩ := before_run A X Y
    (dropTape (dropTape (dropTape w 1) 20) 8) rb.base hr hm i ((sb 2 (by decide)).trans ai) cb
  refine ⟨z,.seq eu (.seq ev (.seq ea (.seq eb ez))),mz.trans (mb.trans (ma.trans mv)),
    fun j hj => (sz j (by omega)).trans ((sb j (by omega)).trans ((sa j (by omega)).trans
      ((sv j (by omega)).trans (su j hj)))),ptr,acc,mem,mark,?_⟩
  unfold Output
  rw [sz 11 (by decide),sz 12 (by decide),sz 13 (by decide),sz 14 (by decide),
    sz 15 (by decide),sz 16 (by decide),sz 17 (by decide),sz 18 (by decide)]
  exact out

set_option maxHeartbeats 750000 in
theorem inspect_run (base : Base n s) (hr : Room n (radix A n))
    (hm : M≤n^2) (i : Fin M) (idx : s.reg 36=1+i.val) (ready : Ready s tag P Q D T)
    (fitsP : ∀ i : Fin M, s.mem (n^3+2*n^2+i.val) < radix A n)
    (fitsQ : ∀ i : Fin M, s.mem (n^3+3*n^2+i.val) < radix A n)
    (state : StateAt s l r lab (4*i.val+4)) :
    ∃ k ≤ 80*ell n+294, ∃ z, Exec A X Y tape inspect s k z ∧ Stable s z 31 ∧
      z.reg 20=13*n^5 ∧ Frame s z (12*n^5+i.val) 1 ∧
      z.mem (12*n^5+i.val)≤1 ∧ (z.mem (12*n^5+i.val)=0 ↔ goodAt tag P Q l r i) := by
  obtain ⟨u,eu,mu,su,ptr,acc,mem,mark,out⟩ := prepare_run A X Y tape base hr hm i idx ready fitsP fitsQ
  have bu : Base n u := ⟨(su _ (by decide)).trans base.1,(su _ (by decide)).trans base.2.1,
    (su _ (by decide)).trans base.2.2⟩
  obtain ⟨t,ht,v,ev,fv,lim,hv⟩ := probes_run A X Y (dropTape tape 59) bu hr
    (state.move (z:=u) (fun _ _ _ => congrFun mu _)) ptr acc out
  have sv : Stable s v 31 := fun j hj => (fv.2 _ (by omega)).trans (su _ hj)
  have mv := fv.1.trans mu
  have v20 := (fv.2 20 (by decide)).trans ptr
  have v19 : v.reg 19=0 ↔ LightAt tag P Q (lightR n) i := by rw [fv.2 19 (by decide),mark]
  have v8 := (fv.2 8 (by decide)).trans mem
  have v9 := (fv.base bu).2.2
  by_cases h : v.reg 19=0
  · refine ⟨59+(t+2),by omega,v.store 8 24,.seq eu (.seq ev (.ifTrue (by omega) (.prim _))),
      sv,v20,?_,?_,?_⟩
    · intro j hj
      simp only [Data.store,v8,if_neg (show j≠12*n^5+i.val by omega),mv]
    · simpa only [Data.store,v8,if_true] using lim
    · simp only [Data.store,v8,if_true,hv,goodAt,v19.mp h,not_true_eq_false,false_or,LightPaired]
  · refine ⟨59+(t+3),by omega,v.store 8 9,.seq eu (.seq ev (.ifFalse (by omega) (.prim _))),
      sv,v20,?_,?_,?_⟩
    · intro j hj
      simp only [Data.store,v8,if_neg (show j≠12*n^5+i.val by omega),mv]
    · simp [Data.store,v8,v9]
    · exact iff_of_true (by simp [Data.store,v8,v9]) (Or.inl (mt v19.mpr h))

end XYSort.RAM.Gap.Propose
end

-- Solutions.MarkRows
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M K : ℕ} {s z : Data} {l r : ℕ → Vertex n} {I : Type}
  {lab : ℕ → I → ℤ} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {D : HeavyData n M K} {T : RoundTape n}
def markOps : List Prim :=
  [.bin 3 .mul 0 0,.bin 3 .mul 3 3,.bin 3 .mul 3 0,.const 20 13,.bin 20 .mul 20 3,
    .const 21 4,.bin 21 .mul 21 0,.const 36 1]

def markRow := Cmd.seq insertFour inspect

def mark := Cmd.seq (straight markOps) (.seq UF.init (rangeLoop 36 34 1 markRow))

set_option maxRecDepth 5000 in
theorem mark_safe : ClockSafe mark := by rfl

set_option maxRecDepth 5000 in
theorem mark_det : ClockDeterministic mark := by rfl

def Marked (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n) (T : RoundTape n)
    (B : Batches tag P Q (lightR n) K) (z : Data) :=
  ∃ (D : HeavyData n M K) (hn : 0<n), HeavyOK tag P Q (lightR n) D ∧
    Ready z tag P Q D T ∧ Locked B D ∧
    let p := proposals tag P Q D T
    let l := left hn p
    let r := right hn p
    let lab := fun k => (Cross.step hn p k).z
    ScheduleOK tag P Q D T l r lab ∧ UF.Pairs z (10*n^5) (enc n) l r (4*M) ∧
      UF.AtTime z (11*n^5) (enc n) l r lab (4*M) ∧
      ∀ i : Fin M, z.mem (12*n^5+i.val) ≤ 1 ∧ (z.mem (12*n^5+i.val) = 0 ↔
        ¬ LightAt tag P Q (lightR n) i ∨ LightPaired P Q l r i)

def Save (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 32≤j ∧ j≠36 → z.reg j=s.reg j

structure Prefix (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (l r : ℕ → Vertex n) (lab : ℕ → I → ℤ) (k : ℕ) (z : Data) : Prop where
  save : Save s z
  ptr : z.reg 20=13*n^5
  frame : Frame s z (12*n^5) (2*n^5)
  state : StateAt z l r lab (4*k)
  bits : ∀ i : Fin M, i.val<k → z.mem (12*n^5+i.val) ≤ 1 ∧ (z.mem (12*n^5+i.val)=0 ↔ goodAt tag P Q l r i)

theorem Prefix.base {k : ℕ} (h : Prefix s tag P Q l r lab k z) (b : Base n s) : Base n z :=
  ⟨(h.save _ (by decide)).trans b.1,(h.save _ (by decide)).trans b.2.1,
    (h.save _ (by decide)).trans b.2.2⟩

theorem Prefix.bump {k j R : ℕ} (h : Prefix s tag P Q l r lab k z) :
    Prefix s tag P Q l r lab k (z.write R 36 j) := by
  refine ⟨fun i hi => ?_,h.ptr,h.frame,h.state.move (fun _ _ _ => rfl),h.bits⟩
  exact (show _ = z.reg i from if_neg (by omega)).trans (h.save i hi)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem markOps_run (base : Base n s) (hr : Room n (radix A n)) :
    ∃ z, Exec A X Y tape (straight markOps) s 8 z ∧ Save s z ∧ z.mem=s.mem ∧
      z.reg 20=13*n^5 ∧ z.reg 21=4*n ∧ z.reg 36=1 := by
  obtain ⟨a,b,c,d,e,f⟩ := hr
  have h2 : n^2<radix A n := by omega
  have h4 : n^4<radix A n := by omega
  have h5 : n^5<radix A n := by omega
  have f0 : 1<radix A n := by omega
  have f1 : 4<radix A n := by omega
  have f2 : 13<radix A n := by omega
  have f3 : 13*n^5<radix A n := by omega
  have f4 : 4*n<radix A n := by omega
  refine ⟨_,straight_exec A X Y markOps tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [markOps,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠20 by omega,
      show j≠21 by omega,show j≠36 by omega,if_false]
  simp (config:={decide:=true}) only [markOps,calculate,Prim.eval,Data.write,Op.eval,if_false,if_true,
    base.1,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,
    Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,and_self]

set_option maxHeartbeats 1050000 in
theorem markRow_run (base : Base n s) (hr : Room n (radix A n)) (hm : M≤n^2)
    (ready : Ready s tag P Q D T) (arr : UF.Pairs s (10*n^5) (enc n) l r (4*M))
    (fitsP : ∀ i : Fin M, s.mem (n^3+2*n^2+i.val) < radix A n)
    (fitsQ : ∀ i : Fin M, s.mem (n^3+3*n^2+i.val) < radix A n)
    (i : Fin M) (idx : z.reg 36=1+i.val) (old : Prefix s tag P Q l r lab i.val z) :
    ∃ u ≤ 160*ell n+650, ∃ y, Exec A X Y tape markRow z u y ∧
      y.reg 36=1+i.val ∧ y.reg 34=z.reg 34 ∧ Prefix s tag P Q l r lab (i.val+1) y := by
  have bz := old.base base
  have bounds : 10*n^5+8*M≤12*n^5 ∧ 12*n^5+M≤13*n^5 ∧
      13*n^5+4*(4*n)≤14*n^5 ∧ n^3+4*n^2<10*n^5 := by
    obtain ⟨_,_,_,_,_,_⟩ := hr;omega
  have az : UF.Pairs z (10*n^5) (enc n) l r (4*M) := by
    intro j hj
    rw [old.frame _ (Or.inl (by omega)),old.frame _ (Or.inl (by omega))]
    exact arr j hj
  obtain ⟨t,ht,v,ev,mv,st⟩ := insertFour_run A X Y tape bz hr hm i idx az old.ptr old.state
  have bv : Base n v := ⟨(mv.1 _ (by decide)).trans bz.1,(mv.1 _ (by decide)).trans bz.2.1,
    (mv.1 _ (by decide)).trans bz.2.2⟩
  have low (j) (hj : j < 10*n^5) : v.mem j=s.mem j :=
    (mv.2 _ (Or.inl (by omega))).trans (old.frame _ (Or.inl (by omega)))
  obtain ⟨k,hk,y,ey,sy,ptr,my,bit⟩ := inspect_run A X Y (dropTape tape t) bv hr hm i
    ((mv.1 _ (by decide)).trans idx) (ready.move hr hm low)
    (fun j => (low _ (by have := j.isLt;omega)).trans_lt (fitsP j))
    (fun j => (low _ (by have := j.isLt;omega)).trans_lt (fitsQ j)) st
  have stable : Stable z y 31 := fun j hj => (sy j hj).trans (mv.1 _ (by omega))
  have hi := i.isLt
  refine ⟨t+k,by omega,y,.seq ev ey,(stable _ (by decide)).trans idx,stable _ (by decide),
    fun j hj => (stable _ (by omega)).trans (old.save _ hj),ptr,?_,?_,?_⟩
  · intro j hj;rw [my _ (by omega),mv.2 _ (by omega),old.frame _ hj]
  · rw [Nat.mul_succ];exact st.move (fun j h _ => my _ (by omega))
  · intro j hj
    by_cases eq : j=i
    · subst j; exact bit
    have ne : j.val≠i.val := fun d => eq (Fin.ext d)
    rw [my _ (by omega),mv.2 _ (by omega)]
    exact old.bits j (by omega)

end XYSort.RAM.Gap.Propose
end

-- Solutions.MarkForest
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M K : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {T : RoundTape n} {B : Batches tag P Q (lightR n) K}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1250000 in
theorem mark_run (hn : 30 ≤ n) (ha : 6 ≤ A.factor) (hm : M≤n^2) (base : Base n s)
    (len : s.reg 34=M) (built : Built tag P Q T B s)
    (fitsP : ∀ i : Fin M, s.mem (n^3+2*n^2+i.val) < radix A n)
    (fitsQ : ∀ i : Fin M, s.mem (n^3+3*n^2+i.val) < radix A n) :
    ∃ u ≤ 3000*n^2+200*M*ell n, ∃ z, Exec A X Y tape mark s u z ∧
      (∀ j, j<2 ∨ j=9 ∨ 32≤j ∧ j≠36 → z.reg j=s.reg j) ∧ Frame s z (12*n^5) (2*n^5) ∧
      Marked tag P Q T B z := by
  obtain ⟨D,pos,ok,ready,chosen,sched,arr,done⟩ := built
  let p := proposals tag P Q D T
  let l := left pos p
  let r := right pos p
  let lab := fun k => (Cross.step pos p k).z
  have hr := room A ha hn
  have bounds : 10*n^5+8*M≤12*n^5 ∧ 11*n^5+4*(4*n)≤12*n^5 ∧
      13*n^5+4*(4*n)≤14*n^5 ∧ 13*n^5+4*(4*n)+1<radix A n ∧ 1+M<radix A n := by
    obtain ⟨_,_,_,_,_,_⟩ := hr;omega
  obtain ⟨v,ev,sv,mv,ptr,count,cur⟩ := markOps_run A X Y tape base hr
  have bv : Base n v := ⟨(sv _ (by decide)).trans base.1,(sv _ (by decide)).trans base.2.1,
    (sv _ (by decide)).trans base.2.2⟩
  obtain ⟨t,ht,u,eu,su,mu,init⟩ := UF.AtTime.start A X Y (dropTape tape 8) v (enc n)
    l r lab bounds.2.2.2.1 bv ptr count
  have iv : Prefix s tag P Q l r lab 0 u :=
    ⟨fun j hj => (su _ (by omega)).trans (sv _ hj),(su _ (by decide)).trans ptr,
      fun j hj => (mu _ (by omega)).trans (congrFun mv j),init,fun _ hl => False.elim (by omega)⟩
  have body (i) (hi : i < M) (a : Data) (w : ℕ → Fin (radix A n))
      (ia : a.reg 36=1+i) (last : a.reg 34=1+M-1) (_ : a.reg 1=1)
      (old : Prefix s tag P Q l r lab i a) :
      ∃ k z, Exec A X Y w markRow a k z ∧ 0≤k ∧ k≤160*ell n+650 ∧
        z.reg 36=1+i ∧ z.reg 34=1+M-1 ∧ z.reg 1=1 ∧
          Prefix s tag P Q l r lab (i+1) (z.write (radix A n) 36 (1+i+1)) := by
    obtain ⟨k,hk,z,ez,zi,zl,hz⟩ := markRow_run A X Y w base hr hm ready arr fitsP fitsQ ⟨i,hi⟩ ia old
    exact ⟨k,z,ez,Nat.zero_le _,hk,zi,zl.trans last,(hz.base base).2.1,hz.bump⟩
  have z34 := (iv.save 34 (by decide)).trans len
  obtain ⟨k,z,ez,_,cost,_,_,_,new⟩ :=
    exec_range_bounds (cur:=36) (last:=34) (one:=1) (base:=1) (m:=M)
      A X Y (dropTape (dropTape tape 8) t) u markRow (Prefix s tag P Q l r lab)
      (fun _ => 0) (fun _ => 160*ell n+650) (by decide) (by decide)
      (by omega) bounds.2.2.2.2 ((su _ (by decide)).trans cur) (by omega)
      (iv.base base).2.1 iv body
  have low (j : ℕ) (hj : j<12*n^5) := new.frame j (Or.inl hj)
  refine ⟨8+(t+k),?_,z,.seq ev (.seq eu ez),new.save,new.frame,D,pos,ok,
    ready.move hr hm (fun j hj => low j (by omega)),chosen,sched,?_,?_,fun i => new.bits i i.isLt⟩
  · rw [rangeCost_const,show (160*ell n+650+3)*M=160*(M*ell n)+653*M by ring] at cost
    rw [show 200*M*ell n=200*(M*ell n) by ring]
    have := hr.2.1
    omega
  · intro j hj;rw [low _ (by omega),low _ (by omega)];exact arr j hj
  · exact done.move (fun j _ hj => low j (by omega))

end XYSort.RAM.Gap.Propose
end

-- Solutions.LightPass
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed Finset
set_option exponentiation.threshold 1100
variable {n M K : ℕ} {U : Program} {s v z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def pass := Cmd.seq makeForest Propose.mark

theorem pass_safe : ClockSafe pass := Bool.and_eq_true_iff.mpr ⟨forest_safe,Propose.mark_safe⟩

theorem pass_det : ClockDeterministic pass := Bool.and_eq_true_iff.mpr ⟨forest_det,Propose.mark_det⟩

set_option maxHeartbeats 1800000 in
theorem pass_correct : BuildsSystems pass := by
  refine ⟨pass_safe,pass_det,?_⟩
  intro n M tag P Q U X Y tape s w sp hn hf hm hq input hp hq' useful
  have large := sp.hn
  have sz := hm.trans (sampleLength_le (by omega))
  have hs := sampleLength_le (n:=n) (by omega)
  have room := Propose.room U (by omega) (show 30≤n by omega)
  obtain ⟨t,ht,a,ea,pr⟩ := forest_run U X Y tape s w sp hn hf hm hq input hp hq'
  obtain ⟨K,B,batch,built⟩ := pr.forest
  have len := (pr.registers 34 (by decide) (by decide)).trans input.count
  obtain ⟨u,hu,z,ez,sz',fz,D,np,ok,ready,chosen,sched,pairs,atTime,flags⟩ :=
    Propose.mark_run U X Y (dropTape tape t) (by omega) (by omega) sz pr.base len built pr.fitsP pr.fitsQ
  have bu := batch_move room sz hq batch (sz' _ (by decide)) (fun j hj => fz _ (Or.inl (by omega)))
  obtain ⟨_,small,mid,big,high,_⟩ := room
  have lo (j) (hj : j<ptrP n ∨ ptrP n+2*n^2≤j) (lj : j<2*n^4 ∨ 14*n^5≤j) :
      z.mem j=s.mem j := (fz _ (by omega)).trans (pr.frame _ hj (by omega))
  refine ⟨t+u,?_,z,.seq ea ez,?_,⟨(sz' _ (by decide)).trans pr.base.1,
    (sz' _ (by decide)).trans pr.base.2.1,(sz' _ (by decide)).trans pr.base.2.2⟩,
    (sz' _ (by decide)).trans ((pr.registers _ (by decide) (by decide)).trans input.len),
    (sz' _ (by decide)).trans ((pr.registers _ (by decide) (by decide)).trans input.scale),
    (sz' _ (by decide)).trans len,ready.1,?_,?_,useful,(fun i => (flags i).1),⟨w,sp.fit,?_,rfl,rfl⟩,K,B,D,np,bu,chosen,ok,ready,sched,pairs,atTime,?_,
    actual_system (by omega) ok sched useful⟩
  · have := rows_mul large hm
    rw [Nat.mul_assoc 200 M] at hu
    omega
  · intro j hj;exact lo _ (by unfold ptrP;omega) (by omega)
  · intro i
    have := (spareSlot n i).isLt
    dsimp only [spareSlot] at this
    rw [lo _ (by unfold ptrP;omega) (by omega)]
    exact input.seeds (spareSlot n i)
  · intro j hj
    rw [lo _ (by unfold ptrP;omega) (by omega)]
    exact input.zero _ (by omega) (by omega)
  · intro i
    rw [lo _ (by unfold ptrP;omega) (by omega)]
    exact input.seeds i
  · intro i
    rw [(flags i).2]
    simp only [accepted,mem_filter,mem_univ,true_and]

theorem rows_of_systems {body : Cmd} {d f e : ℕ} (solver : FitsSystems body d f e) :
    FitsRows (.seq pass body) (12000+d) (max 70 f) (e+3) :=
  of_pass pass_correct solver

theorem main_of_systems (impl : ∃ body d f e, FitsSystems body d f e) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨body,d,f,e,h⟩ := impl
  exact main_of_rows ⟨_,_,_,_,rows_of_systems h⟩

end XYSort.RAM.Request
end

-- Solutions.RecoveryReduction
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
open Endpt
theorem split_risk {e : ℕ} (hn : 200≤n) :
    4/(n:ℝ)^8+(e:ℝ)/(n:ℝ)^5 ≤ ((e+4:ℕ):ℝ)/(n:ℝ)^5 := by
  push_cast
  rw [add_div,add_comm]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast (show 1≤n by omega)) (by decide)))

set_option maxHeartbeats 2500000 in
theorem systems_of_recovered {body : Cmd} {d f e : ℕ} (solver : FitsRecovered body d f e) :
    FitsSystems (.seq findPivots body) (1000100000+d) (max 70 f) (e+4) := by
  obtain ⟨safe,det,solve⟩ := solver
  refine ⟨Bool.and_eq_true_iff.mpr ⟨findPivots_safe,safe⟩,
    Bool.and_eq_true_iff.mpr ⟨findPivots_det,det⟩,?_⟩
  filter_upwards [solve,seed_law,source_two_le,source_cube,matching_bound_eventual,
    eventually_ge_atTop (2^1000),eventually_polylog 25 4 (by decide)]
    with n go law hs cube count hn work
  intro U hf M hm tag P Q hp hq X Y ε perturb a pos mono T useful
  have big : 200≤n := by omega
  have fac : 70≤U.factor := by omega
  have solve := go U (by omega) M hm tag P Q hp hq X Y ε perturb pos mono T useful
  apply fixed_system (by positivity)
  intro K B D np choice heavy some
  obtain ⟨s,out,ready,main⟩ := some
  obtain ⟨J,α,sel⟩ := select_basis main
  obtain ⟨ξ,fixed⟩ := Highlight.report_exists (T:=T) (hp:=np) out choice
    (hm.trans (sampleLength_le (by omega)))
  let G := dates tag P Q D T np ξ
  have limit (i) (hi) (j) := (sel.bound i hi j).trans (Nat.pow_le_pow_right np (by decide : 4≤50))
  obtain ⟨len,bad,prob,pass⟩ := law sel.order sel.system.inputCount.le limit
    (radix_power_lt U n (by omega : 24≤U.factor+1)).le
  let E := univ.filter fun x : Words U n (BlockDraw.middle n) => pivotSeed U big x ∈ bad
  have risk : (E.card:ℝ)/Fintype.card (Words U n (BlockDraw.middle n)) ≤ 4/(n:ℝ)^8 :=
    (slots_fraction (radix_pos U n) (pivotSlot big) (pivotSlot_injective big) bad).trans_le prob
  let post := fun (x : Words U n (BlockDraw.middle n)) (v : BlockDraw.Coins U n) =>
    Reliable (matrixRows tag P Q D T np) J (goodRows tag P Q D T np) len (pivotSeed U big x) ∧
    ∀ z, Recovered U z B D T np G J α → BlockDraw.Seed v z →
        ∀ (tape : ℕ → Fin (radix U n)),
        ∃ t ≤ d*budget n, ∃ y, Exec U X Y tape body z t y ∧ ∃ A B, RowOutput P Q z y A B
  have cont (x) (hx : x∉E) : ∃ F : Finset (BlockDraw.Coins U n),
      (F.card:ℝ)/Fintype.card (BlockDraw.Coins U n) ≤ (e:ℝ)/(n:ℝ)^5 ∧
      ∀ y∉F, post x y := by
    have ok := pass (pivotSeed U big x) (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
    by_cases ex : ∃ z, Recovered U z B D T np G J α
    · obtain ⟨F,r,run⟩ := solve K B D np G J α heavy ex
      exact ⟨F,r,fun y hy => ⟨ok,run y hy⟩⟩
    exact ⟨∅,by simp;positivity,fun y _ => ⟨ok,fun z h => False.elim (ex ⟨z,h⟩)⟩⟩
  obtain ⟨F,risk',proceed⟩ :=
    BlockDraw.conditional U post E (by positivity : (0:ℝ)≤(e:ℝ)/(n:ℝ)^5) risk cont
  refine ⟨F,risk'.trans (split_risk big),?_⟩
  intro v hv y sys batch rd ma tape
  obtain ⟨ok,run⟩ := proceed v hv
  obtain ⟨t,ht,z,ez,_,low,done,seed⟩ := findPivots_run U X Y tape fac hn count work hm hs cube
    sys batch choice rd ma fixed sel ok
  obtain ⟨u,hu,w,ew,A,C,result⟩ := run z done seed (dropTape tape t)
  refine ⟨t+u,?_,w,.seq ez ew,A,C,{result with sample := ?_}⟩
  · have room : n^2≤budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [Nat.add_mul]
    omega
  · obtain ⟨a,b,c,d,_⟩ := Batch.spaces (by omega : 30≤n)
    have := sampleLength_le (by omega : 2≤n)
    exact fun j hj => (result.sample j hj).trans (low _ (by omega))



end XYSort.RAM.Request
end

section
open XYSort XYSort.RAM XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
open Endpt
theorem solution (impl : ∃ body d f e, FitsRecovered body d f e) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨body,d,f,e,proof⟩ := impl
  exact main_of_systems ⟨_,_,_,_,systems_of_recovered proof⟩
end
