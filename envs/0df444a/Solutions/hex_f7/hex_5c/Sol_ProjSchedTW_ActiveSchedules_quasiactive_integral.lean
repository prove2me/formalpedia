-- Prove2me | solution 1 for ProjSchedTW.ActiveSchedules.quasiactive_integral
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:45:02.068525+00:00
-- url     : https://prove2.me/submissions/b5d72b3f-fdd9-44a7-99b5-c1ff48599201

import Mathlib
import Definitions.hex_3d.hex_a9.Def_ProjSchedTW_ActiveSchedules_Project
import Definitions.hex_11.hex_98.Def_ProjSchedTW_ActiveSchedules_Shifts
set_option autoImplicit false
namespace ProjSchedTW.ActiveSchedules

lemma poly_closed {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2))) :
    IsClosed (orderPolyhedron P O) := by
  have : orderPolyhedron P O = {S | S 0 = 0} ∩ (⋂ i, {S | 0 ≤ S i}) ∩
      (⋂ e ∈ P.E, {S : Fin (n + 2) → ℝ | (P.δ e.1 e.2 : ℝ) ≤ S e.2 - S e.1}) ∩
      (⋂ e ∈ O, {S : Fin (n + 2) → ℝ | S e.1 + (P.p e.1 : ℝ) ≤ S e.2}) := by
    ext S
    simp only [orderPolyhedron, timeFeasibleSet, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iInter]
    tauto
  rw [this]
  refine (((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_biInter fun e _ => isClosed_le continuous_const
      ((continuous_apply _).sub (continuous_apply _)))).inter
    (isClosed_biInter fun e _ => isClosed_le
      ((continuous_apply _).add continuous_const) (continuous_apply _))

lemma poly_inf {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    {S S' : Fin (n + 2) → ℝ} (h : S ∈ orderPolyhedron P O) (h' : S' ∈ orderPolyhedron P O) :
    S ⊓ S' ∈ orderPolyhedron P O := by
  obtain ⟨⟨a0, a1, a2⟩, a3⟩ := h
  obtain ⟨⟨b0, b1, b2⟩, b3⟩ := h'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [a0, b0]
  · intro i; simp [a1 i, b1 i]
  · intro e he
    have c1 := a2 e he
    have c2 := b2 e he
    simp only [Pi.inf_apply]
    rcases le_total (S e.1) (S' e.1) with h | h <;> rcases le_total (S e.2) (S' e.2) with h' | h'
    · rw [min_eq_left h, min_eq_left h']; exact c1
    · rw [min_eq_left h, min_eq_right h']; linarith
    · rw [min_eq_right h, min_eq_left h']; linarith
    · rw [min_eq_right h, min_eq_right h']; exact c2
  · intro e he
    have c1 := a3 e he
    have c2 := b3 e he
    simp only [Pi.inf_apply]
    rcases le_total (S e.1) (S' e.1) with h | h
    · rw [min_eq_left h]; exact le_min c1 (by linarith)
    · rw [min_eq_right h]; exact le_min (by linarith) c2

lemma poly_feasible {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ feasibleSet P) : orderPolyhedron P (scheduleOrder P S) ⊆ feasibleSet P := by
  intro S' hS'
  refine ⟨hS'.1, hS'.1.1, hS'.1.2.1, fun k t ht => ?_⟩
  classical
  by_cases hA : (activeSet P S' t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P S' t) S hA
    have hsub : activeSet P S' t ⊆ activeSet P S (S m) := by
      intro i hi
      have hi' := hi
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hm ⊢
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him; exact lt_add_of_pos_right _ (by
          have := lt_of_le_of_lt hi'.1 hi'.2
          have hp : (0 : ℝ) < P.p i := by linarith
          exact hp)
      · by_contra hnot
        push Not at hnot
        have hord : (i, m) ∈ scheduleOrder P S := by
          refine ⟨him, ?_⟩
          simpa using hnot
        have := hS'.2 _ hord
        simp only at this
        linarith [hm.1, hm.2, hi'.1, hi'.2]
    have h0 : 0 ≤ S m := hS.1.2.1 m
    calc usage P S' k t = ∑ i ∈ activeSet P S' t, P.r i k := rfl
      _ ≤ ∑ i ∈ activeSet P S (S m), P.r i k :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ P.R k := hS.2.2.2 k _ h0
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    simp [usage, hA]



lemma feasible_eq {n : ℕ} {K : Type} (P : Project n K) :
    feasibleSet P = ⋃ O ∈ scheduleOrder P '' feasibleSet P, orderPolyhedron P O := by
  ext S
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · intro hS
    exact ⟨scheduleOrder P S, ⟨S, hS, rfl⟩, ⟨hS.1, fun e he => he.2⟩⟩
  · rintro ⟨O, ⟨S₀, hS₀, rfl⟩, hS⟩
    exact poly_feasible P hS₀ hS

lemma feasible_closed {n : ℕ} {K : Type} (P : Project n K) : IsClosed (feasibleSet P) := by
  rw [feasible_eq P]
  exact (Set.toFinite _).isClosed_biUnion fun O _ => poly_closed P O

lemma exists_best {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    {T : Fin (n + 2) → ℝ} (hT : T ∈ orderPolyhedron P O) :
    ∃ M ∈ orderPolyhedron P O, ∀ S' ∈ orderPolyhedron P O, M (Fin.last (n + 1)) ≤ S' (Fin.last (n + 1)) := by
  have hc : IsCompact (orderPolyhedron P O ∩ Set.Icc (0 : Fin (n + 2) → ℝ) T) :=
    isCompact_Icc.inter_left (poly_closed P O)
  obtain ⟨M, hM, hmin⟩ := hc.exists_isMinOn ⟨T, hT, fun i => hT.1.2.1 i, le_rfl⟩
    (continuous_apply (Fin.last (n + 1))).continuousOn
  refine ⟨M, hM.1, fun S' hS' => ?_⟩
  have hk : S' ⊓ T ∈ orderPolyhedron P O ∩ Set.Icc (0 : Fin (n + 2) → ℝ) T :=
    ⟨poly_inf P O hS' hT, fun i => le_inf (hS'.1.2.1 i) (hT.1.2.1 i), inf_le_right⟩
  have := hmin hk
  simp only [Set.mem_setOf_eq] at this
  exact this.trans (inf_le_left (a := S' (Fin.last (n + 1))) (b := T (Fin.last (n + 1))))

theorem eao_main {n : ℕ} {K : Type} (P : Project n K)
    (h : (feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, Minimal (· ∈ feasibleSet P) S ∧ IsActive P S ∧ IsOptimal P S := by
  classical
  have key : ∀ O ∈ scheduleOrder P '' feasibleSet P, ∃ M, M ∈ orderPolyhedron P O ∧
      ∀ S' ∈ orderPolyhedron P O, M (Fin.last (n + 1)) ≤ S' (Fin.last (n + 1)) := by
    rintro O ⟨T, hT, rfl⟩
    exact exists_best P _ (T := T) ⟨hT.1, fun e he => he.2⟩
  choose! g hg1 hg2 using key
  obtain ⟨O0, hO0, hmin⟩ := Set.exists_min_image (scheduleOrder P '' feasibleSet P)
    (fun O => g O (Fin.last (n + 1))) (Set.toFinite _) (h.image _)
  have hS1f : g O0 ∈ feasibleSet P := by
    obtain ⟨T, hT, rfl⟩ := hO0
    exact poly_feasible P hT (hg1 _ ⟨T, hT, rfl⟩)
  have hS1o : ∀ S' ∈ feasibleSet P, g O0 (Fin.last (n + 1)) ≤ S' (Fin.last (n + 1)) := by
    intro S' hS'
    have hm : scheduleOrder P S' ∈ scheduleOrder P '' feasibleSet P := ⟨S', hS', rfl⟩
    exact (hmin _ hm).trans (hg2 _ hm S' ⟨hS'.1, fun e he => he.2⟩)
  set S1 := g O0 with hS1
  have hc : IsCompact (feasibleSet P ∩ Set.Icc (0 : Fin (n + 2) → ℝ) S1) :=
    isCompact_Icc.inter_left (feasible_closed P)
  obtain ⟨S, hS, hSmin⟩ := hc.exists_isMinOn ⟨S1, hS1f, fun i => hS1f.1.2.1 i, le_rfl⟩
    (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).continuousOn
  have hmin' : Minimal (· ∈ feasibleSet P) S := by
    refine ⟨hS.1, fun S' hS'f hle => ?_⟩
    have hmem : S' ∈ feasibleSet P ∩ Set.Icc (0 : Fin (n + 2) → ℝ) S1 :=
      ⟨hS'f, fun i => hS'f.1.2.1 i, hle.trans hS.2.2⟩
    have h1 : ∑ i, S i ≤ ∑ i, S' i := hSmin hmem
    intro i
    by_contra hlt
    push Not at hlt
    have : ∑ i, S' i < ∑ i, S i :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
    linarith
  refine ⟨S, hmin', ⟨hS.1, ?_⟩, hS.1, fun S' hS' => ?_⟩
  · rintro ⟨S', ⟨_, hS'f, _⟩, hle, hne⟩
    exact hne (funext fun i => le_antisymm (hle i) (hmin'.2 hS'f hle i))
  · exact (hS.2.2 (Fin.last (n + 1))).trans (hS1o S' hS')


lemma convex_feasible {n : ℕ} {K : Type} (P : Project n K) (S S' : Fin (n + 2) → ℝ)
    (hS : S ∈ feasibleSet P) (hS' : S' ∈ feasibleSet P)
    (hO : scheduleOrder P S ⊆ scheduleOrder P S') (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • S + b • S' ∈ feasibleSet P := by
  obtain ⟨⟨hT0, hTn, hTa⟩, hR0, hRn, hRu⟩ := hS
  obtain ⟨⟨hT0', hTn', hTa'⟩, hR0', hRn', hRu'⟩ := hS'
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hT0, hT0']
  · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hTn i, hTn' i]
  · intro e he
    have h1 := hTa e he
    have h2 := hTa' e he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd : (P.δ e.1 e.2 : ℝ) = a * P.δ e.1 e.2 + b * P.δ e.1 e.2 := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · simp [hT0, hT0']
  · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hTn i, hTn' i]
  · intro k t ht
    set T := a • S + b • S' with hT
    classical
    by_cases hne : (activeSet P T t).Nonempty
    · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ S hne
      have key : activeSet P T t ⊆ activeSet P S (S i0) := by
        intro j hj
        have hj' := hj
        have hi0' := hi0
        simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj' hi0' ⊢
        refine ⟨hmax j hj, ?_⟩
        by_contra hcon
        push_neg at hcon
        by_cases hji : j = i0
        · subst hji
          have : T j = a * S j + b * S' j := rfl
          have hp : (0:ℝ) ≤ P.p j := Nat.cast_nonneg _
          have := hj'.1; have := hj'.2
          linarith
        · have hmem : (j, i0) ∈ scheduleOrder P S := ⟨hji, hcon⟩
          have h2 := hO hmem
          have h2' : S' j + (P.p j : ℝ) ≤ S' i0 := h2.2
          have h3 : T i0 = a * S i0 + b * S' i0 := rfl
          have h4 : T j = a * S j + b * S' j := rfl
          have h5 := hi0'.1
          have h6 := hj'.2
          nlinarith
      have hsub : usage P T k t ≤ usage P S k (S i0) := by
        unfold usage
        exact Finset.sum_le_sum_of_subset key
      exact hsub.trans (hRu k _ (hRn i0))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : usage P T k t = 0 := by simp [usage, hne]
      omega

lemma scn_main {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ) :
    (IsActive P S → IsSemiactive P S) ∧
      (IsSemiactive P S → IsPseudoactive P S) ∧
      (IsPseudoactive P S → IsQuasiactive P S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hS, hn⟩
    refine ⟨hS, ?_⟩
    rintro ⟨S', hl, hs⟩
    exact hn ⟨S', hl.1, hs⟩
  · rintro ⟨hS, hn⟩
    refine ⟨hS, ?_⟩
    rintro ⟨S', ⟨hg, hmono⟩, hs⟩
    apply hn
    refine ⟨S', ⟨hg, ?_⟩, hs⟩
    obtain ⟨_, hS', _⟩ := hg
    have hpath : ∀ τ : unitInterval, (S + (τ : ℝ) • (S' - S)) ∈ feasibleSet P := by
      intro τ
      have h0 := τ.2.1
      have h1 := τ.2.2
      rcases hmono with hO | hO
      · have := convex_feasible P S S' hS hS' hO (1 - τ) τ (by linarith) h0 (by ring)
        convert this using 1
        ext i; simp; ring
      · have := convex_feasible P S' S hS' hS hO τ (1 - τ) h0 (by linarith) (by ring)
        convert this using 1
        ext i; simp; ring
    refine ⟨fun τ => S + (τ : ℝ) • (S' - S), ?_, ?_, ?_, hpath⟩
    · fun_prop
    · ext i; simp
    · ext i; simp
  · rintro ⟨hS, hn⟩
    refine ⟨hS, ?_⟩
    rintro ⟨S', ⟨hg, hp⟩, hs⟩
    exact hn ⟨S', ⟨hg, Or.inl hp⟩, hs⟩

lemma exists_small (s : Finset ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, 0 < x → ε < x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h⟩ := ih
    by_cases hpa : 0 < a
    · refine ⟨min ε (a / 2), lt_min hε (by linarith), ?_⟩
      intro x hx hx0
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (h x hx hx0)
    · refine ⟨ε, hε, ?_⟩
      intro x hx hx0
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact absurd hx0 hpa
      · exact h x hx hx0

def Tight {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ) (i j : Fin (n + 2)) : Prop :=
  ((i, j) ∈ P.E ∧ S j = S i + (P.δ i j : ℝ)) ∨ (i ≠ j ∧ S j = S i + (P.p i : ℝ))

lemma shift_contra {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ)
    (hQ : IsQuasiactive P S) (U : Set (Fin (n + 2))) (h0 : (0 : Fin (n + 2)) ∉ U)
    (hne : U.Nonempty) (hcl : ∀ i a, a ∈ U → Tight P S i a → i ∈ U) : False := by
  classical
  obtain ⟨hF, hnot⟩ := hQ
  obtain ⟨⟨hT0, hTn, hTa⟩, hR0, hRn, hRu⟩ := hF
  obtain ⟨ε, hε, hG⟩ := exists_small
    ((Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).image
        (fun xy => |S xy.1 + (P.p xy.1 : ℝ) - S xy.2|) ∪
      (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).image
        (fun xy => S xy.2 - S xy.1 - (P.δ xy.1 xy.2 : ℝ)) ∪
      (Finset.univ : Finset (Fin (n + 2))).image S)
  have hG1 : ∀ x y, 0 < |S x + (P.p x : ℝ) - S y| → ε < |S x + (P.p x : ℝ) - S y| := by
    intro x y h
    exact hG _ (by simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
                   exact Or.inl (Or.inl ⟨(x, y), rfl⟩)) h
  have hG2 : ∀ x y, 0 < S y - S x - (P.δ x y : ℝ) → ε < S y - S x - (P.δ x y : ℝ) := by
    intro x y h
    exact hG _ (by simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
                   exact Or.inl (Or.inr ⟨(x, y), rfl⟩)) h
  have hG3 : ∀ y, 0 < S y → ε < S y := by
    intro y h
    exact hG _ (by simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
                   exact Or.inr ⟨y, rfl⟩) h
  have hpos : ∀ a ∈ U, 0 < S a := by
    intro a ha
    by_contra hle
    have hz : S a = 0 := le_antisymm (not_lt.1 hle) (hTn a)
    have hna : (0 : Fin (n + 2)) ≠ a := fun h => h0 (h ▸ ha)
    exact h0 (hcl 0 a ha (Or.inr ⟨hna, by simp [hz, hT0, P.p_zero]⟩))
  have hsl_arc : ∀ x y, (x, y) ∈ P.E → x ∉ U → y ∈ U →
      ε ≤ S y - S x - (P.δ x y : ℝ) := by
    intro x y hxy hx hy
    have hg := hTa (x, y) hxy
    simp only at hg
    rcases eq_or_lt_of_le (sub_nonneg.2 (by linarith : (P.δ x y : ℝ) ≤ S y - S x)) with h | h
    · exact absurd (hcl x y hy (Or.inl ⟨hxy, by linarith⟩)) hx
    · exact (hG2 x y (by linarith)).le
  have hsl_ord : ∀ x y, x ∉ U → y ∈ U → S x + (P.p x : ℝ) ≤ S y →
      ε ≤ S y - (S x + (P.p x : ℝ)) := by
    intro x y hx hy hle
    rcases eq_or_lt_of_le (sub_nonneg.2 hle) with h | h
    · have hxy : x ≠ y := fun e => hx (e ▸ hy)
      exact absurd (hcl x y hy (Or.inr ⟨hxy, by linarith⟩)) hx
    · have h2 : 0 < |S x + (P.p x : ℝ) - S y| := by
        rw [abs_pos]; intro e; linarith
      have := hG1 x y h2
      rw [abs_sub_comm, abs_of_pos h] at this
      exact this.le
  set S' : Fin (n + 2) → ℝ := fun a => if a ∈ U then S a - ε else S a with hS'
  have hS'U : ∀ a ∈ U, S' a = S a - ε := fun a ha => by simp [hS', ha]
  have hS'N : ∀ a, a ∉ U → S' a = S a := fun a ha => by simp [hS', ha]
  have hS'0 : S' 0 = 0 := by rw [hS'N _ h0, hT0]
  have hS'n : ∀ i, 0 ≤ S' i := by
    intro i
    by_cases hi : i ∈ U
    · rw [hS'U i hi]; linarith [hG3 i (hpos i hi)]
    · rw [hS'N i hi]; exact hTn i
  have hS'a : ∀ e ∈ P.E, (P.δ e.1 e.2 : ℝ) ≤ S' e.2 - S' e.1 := by
    rintro ⟨x, y⟩ hxy
    have hg := hTa (x, y) hxy
    simp only at hg ⊢
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · rw [hS'U x hx, hS'U y hy]; linarith
    · rw [hS'U x hx, hS'N y hy]; linarith
    · rw [hS'N x hx, hS'U y hy]; linarith [hsl_arc x y hxy hx hy]
    · rw [hS'N x hx, hS'N y hy]; linarith
  have hact : ∀ t : ℝ, 0 ≤ t → ∃ t', 0 ≤ t' ∧ activeSet P S' t ⊆ activeSet P S t' := by
    intro t ht
    by_cases hc : ∃ a ∈ U, a ∈ activeSet P S' t ∧ t < S a
    · obtain ⟨a0, ha0, ha0a, hta0⟩ := hc
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha0a
      rw [hS'U a0 ha0] at ha0a
      refine ⟨t + ε, by linarith, ?_⟩
      intro j hj
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hjU : j ∈ U
      · rw [hS'U j hjU] at hj
        constructor <;> linarith [hj.1, hj.2]
      · rw [hS'N j hjU] at hj
        refine ⟨by linarith [hj.1], ?_⟩
        by_contra hcon
        push Not at hcon
        have hjne : j ≠ a0 := fun e => hjU (e ▸ ha0)
        have hnz : 0 < |S j + (P.p j : ℝ) - S a0| := by
          rw [abs_pos]; intro e
          exact hjU (hcl j a0 ha0 (Or.inr ⟨hjne, by linarith⟩))
        have := hG1 j a0 hnz
        have hlt : |S j + (P.p j : ℝ) - S a0| < ε := by
          rw [abs_lt]; constructor <;> linarith [hj.1, hj.2, ha0a.1]
        linarith
    · refine ⟨t, ht, ?_⟩
      intro j hj
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hjU : j ∈ U
      · rw [hS'U j hjU] at hj
        have : ¬ t < S j := fun h => hc ⟨j, hjU, by
          simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hS'U j hjU]; exact hj, h⟩
        constructor <;> linarith [hj.1, hj.2, not_lt.1 this]
      · rw [hS'N j hjU] at hj; exact hj
  have hF' : S' ∈ feasibleSet P := by
    refine ⟨⟨hS'0, hS'n, hS'a⟩, hS'0, hS'n, ?_⟩
    intro k t ht
    obtain ⟨t', ht', hsub⟩ := hact t ht
    exact (Finset.sum_le_sum_of_subset hsub).trans (hRu k t' ht')
  obtain ⟨a, ha⟩ := hne
  have hneq : S' ≠ S := by
    intro h
    have := congrFun h a
    rw [hS'U a ha] at this
    linarith
  have hle : S' ≤ S := by
    intro i
    by_cases hi : i ∈ U
    · rw [hS'U i hi]; linarith
    · rw [hS'N i hi]
  refine hnot ⟨S', ⟨⟨⟨⟨hT0, hTn, hTa⟩, hR0, hRn, hRu⟩, hF', hneq⟩, ?_⟩, hle, hneq⟩
  rintro ⟨x, y⟩ ⟨hxy, hord⟩
  refine ⟨hxy, ?_⟩
  simp only at hxy hord ⊢
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · rw [hS'U x hx, hS'U y hy]; linarith
  · rw [hS'U x hx, hS'N y hy]; linarith
  · rw [hS'N x hx, hS'U y hy]; linarith [hsl_ord x y hx hy hord]
  · rw [hS'N x hx, hS'N y hy]; exact hord

lemma main_part1 {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ)
    (hQ : IsQuasiactive P S) :
    S 0 = 0 ∧ ∀ j : Fin (n + 2), j ≠ 0 → ∃ i : Fin (n + 2),
        ((i, j) ∈ P.E ∧ S j = S i + (P.δ i j : ℝ)) ∨ (i ≠ j ∧ S j = S i + (P.p i : ℝ)) := by
  refine ⟨hQ.1.1.1, fun j hj => ?_⟩
  by_contra h
  refine shift_contra P S hQ {j} (by simpa [eq_comm] using hj) ⟨j, rfl⟩ ?_
  intro i a ha ht
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact absurd ⟨i, ht⟩ h

lemma main_part2 {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ)
    (hQ : IsQuasiactive P S) (i : Fin (n + 2)) : ∃ m : ℕ, S i = (m : ℝ) := by
  have hall : ∀ a, Relation.ReflTransGen (Tight P S) 0 a := by
    by_contra h
    push Not at h
    refine shift_contra P S hQ {a | ¬ Relation.ReflTransGen (Tight P S) 0 a}
      (by simpa using Relation.ReflTransGen.refl) h ?_
    intro i a ha ht hi
    exact ha (hi.tail ht)
  have hint : ∀ a, ∃ z : ℤ, S a = z := by
    intro a
    induction hall a with
    | refl => exact ⟨0, by simp [hQ.1.1.1]⟩
    | @tail b c _ ht ih =>
      obtain ⟨z, hz⟩ := ih
      rcases ht with ⟨_, h⟩ | ⟨_, h⟩
      · exact ⟨z + P.δ b c, by rw [h, hz]; push_cast; ring⟩
      · exact ⟨z + (P.p b : ℤ), by rw [h, hz]; push_cast; ring⟩
  obtain ⟨z, hz⟩ := hint i
  have hz0 : 0 ≤ z := by
    have := hQ.1.1.2.1 i
    rw [hz] at this
    exact_mod_cast this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
  exact ⟨m, by rw [hz]; simp⟩

theorem main {n : ℕ} {K : Type} (P : Project n K) :
    (∀ S : Fin (n + 2) → ℝ, IsQuasiactive P S →
      S 0 = 0 ∧ ∀ j : Fin (n + 2), j ≠ 0 → ∃ i : Fin (n + 2),
        ((i, j) ∈ P.E ∧ S j = S i + (P.δ i j : ℝ)) ∨ (i ≠ j ∧ S j = S i + (P.p i : ℝ))) ∧
    (∀ S : Fin (n + 2) → ℝ, IsQuasiactive P S → ∀ i : Fin (n + 2), ∃ m : ℕ, S i = (m : ℝ)) ∧
    ((feasibleSet P).Nonempty ↔
      ∃ S : Fin (n + 2) → ℝ, IsOptimal P S ∧ ∀ i : Fin (n + 2), ∃ m : ℕ, S i = (m : ℝ)) := by
  refine ⟨fun S hQ => main_part1 P S hQ, fun S hQ i => main_part2 P S hQ i, ?_⟩
  constructor
  · intro h
    obtain ⟨S, _, hA, hO⟩ := eao_main P h
    have hQ := (scn_main P S).2.2 ((scn_main P S).2.1 ((scn_main P S).1 hA))
    exact ⟨S, hO, fun i => main_part2 P S hQ i⟩
  · rintro ⟨S, hO, _⟩
    exact ⟨S, hO.1⟩

end ProjSchedTW.ActiveSchedules

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.ActiveSchedules.Project n K) :
    (∀ S : Fin (n + 2) → ℝ, ProjSchedTW.ActiveSchedules.IsQuasiactive P S →
      S 0 = 0 ∧ ∀ j : Fin (n + 2), j ≠ 0 → ∃ i : Fin (n + 2),
        ((i, j) ∈ P.E ∧ S j = S i + (P.δ i j : ℝ)) ∨ (i ≠ j ∧ S j = S i + (P.p i : ℝ))) ∧
    (∀ S : Fin (n + 2) → ℝ, ProjSchedTW.ActiveSchedules.IsQuasiactive P S →
      ∀ i : Fin (n + 2), ∃ m : ℕ, S i = (m : ℝ)) ∧
    ((ProjSchedTW.ActiveSchedules.feasibleSet P).Nonempty ↔
      ∃ S : Fin (n + 2) → ℝ, ProjSchedTW.ActiveSchedules.IsOptimal P S ∧
        ∀ i : Fin (n + 2), ∃ m : ℕ, S i = (m : ℝ)) :=
  ProjSchedTW.ActiveSchedules.main P
