-- Prove2me | solution 1 for MultiSpinCounting.Positive.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:00.967766+00:00
-- url     : https://prove2.me/submissions/64c70dd3-8680-42c0-ae25-38f3e176aa94

import Mathlib
import Definitions.hex_29.hex_7c.Def_MultiSpinCounting_Positive_Instance

open MultiSpinCounting.Positive
open Classical

namespace L32

variable {n q : ℕ}

/-- Total extension of a configuration on the active carrier. -/
noncomputable def tot (S : Finset (Fin n)) (d : Fin q) (σ : {u // u ∈ S} → Fin q) :
    Fin n → Fin q :=
  fun u => if h : u ∈ S then σ ⟨u, h⟩ else d

/-- Weight of a total configuration on an active set `S`. -/
noncomputable def WtS (f : Fin n → Fin q → ℝ) (A : Fin n → Fin n → Fin q → Fin q → ℝ)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (τ : Fin n → Fin q) : ℝ :=
  (∏ u ∈ S, f u (τ u)) *
    ∏ u ∈ S, ∏ w ∈ S, if u < w ∧ G.Adj u w then A u w (τ u) (τ w) else 1

theorem tot_val (S : Finset (Fin n)) (d : Fin q) (σ : {u // u ∈ S} → Fin q) (u : {u // u ∈ S}) :
    tot S d σ u.val = σ u := by
  simp [tot, u.2]

theorem weight_eq (Φ : Instance n q ℝ) (d : Fin q) (σ : {u // u ∈ Φ.active} → Fin q) :
    weight Φ σ = WtS Φ.field Φ.interaction Φ.graph Φ.active (tot Φ.active d σ) := by
  unfold weight WtS
  congr 1
  · rw [← Finset.prod_coe_sort Φ.active]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    rw [tot_val]
  · rw [← Finset.prod_coe_sort Φ.active]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    rw [← Finset.prod_coe_sort Φ.active]
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [tot_val, tot_val]

theorem sum_congr_set {S T : Finset (Fin n)} (h : S = T) (d : Fin q)
    (G : (Fin n → Fin q) → ℝ) :
    ∑ σ : ({u // u ∈ S} → Fin q), G (tot S d σ) = ∑ σ : ({u // u ∈ T} → Fin q), G (tot T d σ) := by
  subst h; rfl

/-- Splitting off the spin at `v`. -/
theorem sum_split (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) (d : Fin q)
    (G : (Fin n → Fin q) → ℝ) :
    ∑ σ : ({u // u ∈ S} → Fin q), G (tot S d σ) =
      ∑ c : Fin q, ∑ π : ({u // u ∈ S.erase v} → Fin q),
        G (Function.update (tot (S.erase v) d π) v c) := by
  let e : Fin q × ({u // u ∈ S.erase v} → Fin q) ≃ ({u // u ∈ S} → Fin q) :=
    { toFun := fun x u => if h : u.val = v then x.1 else x.2 ⟨u.val, Finset.mem_erase.2 ⟨h, u.2⟩⟩
      invFun := fun σ => (σ ⟨v, hv⟩, fun u => σ ⟨u.val, Finset.mem_of_mem_erase u.2⟩)
      left_inv := by
        rintro ⟨c, π⟩
        simp only [dite_true, Prod.mk.injEq, true_and]
        funext u
        have : u.val ≠ v := (Finset.mem_erase.1 u.2).1
        simp [this]
      right_inv := by
        intro σ
        funext u
        by_cases h : u.val = v
        · simp only [h, dite_true]
          congr 1; exact Subtype.ext h.symm
        · simp [h] }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e]
  intro x
  congr 1
  funext u
  by_cases h : u = v
  · subst h; simp [tot, e, hv]
  · simp only [tot, e, Function.update_of_ne h, Equiv.coe_fn_mk, Finset.mem_erase, ne_eq, h,
      not_false_eq_true, true_and]
    by_cases hu : u ∈ S <;> simp [hu, h]


theorem prod_update (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) (f : Fin n → Fin q → ℝ)
    (τ : Fin n → Fin q) (c : Fin q) :
    ∏ u ∈ S, f u (Function.update τ v c u) = f v c * ∏ u ∈ S.erase v, f u (τ u) := by
  rw [← Finset.mul_prod_erase S _ hv, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun u hu => ?_)
  rw [Function.update_of_ne (Finset.mem_erase.1 hu).1]

theorem WtS_update (f : Fin n → Fin q → ℝ) (A : Fin n → Fin n → Fin q → Fin q → ℝ)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S)
    (hsym : ∀ u ∈ S, G.Adj v u → ∀ x y, A u v x y = A v u y x)
    (τ : Fin n → Fin q) (c : Fin q) :
    WtS f A G S (Function.update τ v c) =
      f v c * (∏ u ∈ S.erase v, if G.Adj v u then A v u c (τ u) else 1) *
        WtS f A G (S.erase v) τ := by
  unfold WtS
  rw [prod_update S v hv]
  set τ' := Function.update τ v c with hτ'
  have hτv : τ' v = c := Function.update_self _ _ _
  have hτu : ∀ u ∈ S.erase v, τ' u = τ u := fun u hu =>
    Function.update_of_ne (Finset.mem_erase.1 hu).1 _ _
  have h2 : (∏ u ∈ S, ∏ w ∈ S, if u < w ∧ G.Adj u w then A u w (τ' u) (τ' w) else 1) =
      (∏ u ∈ S.erase v, if G.Adj v u then A v u c (τ u) else 1) *
        ∏ u ∈ S.erase v, ∏ w ∈ S.erase v, if u < w ∧ G.Adj u w then A u w (τ u) (τ w) else 1 := by
    rw [← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase S _ hv]
    simp only [lt_irrefl, false_and, if_false, one_mul]
    have hin : ∀ u ∈ S.erase v,
        (∏ w ∈ S, if u < w ∧ G.Adj u w then A u w (τ' u) (τ' w) else 1) =
          (if u < v ∧ G.Adj u v then A u v (τ u) c else 1) *
            ∏ w ∈ S.erase v, if u < w ∧ G.Adj u w then A u w (τ u) (τ w) else 1 := by
      intro u hu
      rw [← Finset.mul_prod_erase S _ hv, hτv, hτu u hu]
      congr 1
      refine Finset.prod_congr rfl (fun w hw => ?_)
      rw [hτu w hw]
    rw [Finset.prod_congr rfl hin, Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun u hu => ?_)
    have huv : u ≠ v := (Finset.mem_erase.1 hu).1
    have huS : u ∈ S := Finset.mem_of_mem_erase hu
    rw [hτv, hτu u hu]
    by_cases hadj : G.Adj v u
    · have hadj' : G.Adj u v := hadj.symm
      rcases lt_or_gt_of_ne huv with h | h
      · simp [hadj, hadj', h, not_lt.2 h.le, hsym u huS hadj]
      · simp [hadj, hadj', h, not_lt.2 h.le]
    · have hadj' : ¬ G.Adj u v := fun h => hadj h.symm
      simp [hadj, hadj']
  rw [h2]; ring


theorem mem_neighbors (Φ : Instance n q ℝ) (v u : Fin n) :
    u ∈ neighbors Φ v ↔ u ∈ Φ.active ∧ Φ.graph.Adj v u := by
  simp [neighbors]

theorem neighbors_subset_erase (Φ : Instance n q ℝ) (v : Fin n) :
    neighbors Φ v ⊆ Φ.active.erase v := by
  intro u hu
  rw [mem_neighbors] at hu
  exact Finset.mem_erase.2 ⟨fun h => Φ.graph.loopless.irrefl v (h ▸ hu.2), hu.1⟩

theorem prod_adj_eq (Φ : Instance n q ℝ) (v : Fin n) (g : Fin n → ℝ) :
    (∏ u ∈ Φ.active.erase v, if Φ.graph.Adj v u then g u else 1) = ∏ u ∈ neighbors Φ v, g u := by
  rw [← Finset.prod_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_erase, mem_neighbors]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => Φ.graph.loopless.irrefl v (h ▸ h2), h1⟩, h2⟩

theorem prod_mem_eq (Φ : Instance n q ℝ) (v : Fin n) (g : Fin n → ℝ) :
    (∏ u ∈ Φ.active.erase v, if u ∈ neighbors Φ v then g u else 1) = ∏ u ∈ neighbors Φ v, g u := by
  rw [← Finset.prod_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨neighbors_subset_erase Φ v h, h⟩

/-- Telescoping along an ordered finset. -/
theorem telescope (T : Finset (Fin n)) (g : Finset (Fin n) → ℝ) (hg : ∀ s, g s ≠ 0) :
    ∏ i ∈ T, g (T.filter (· ≤ i)) / g (T.filter (· < i)) = g T / g ∅ := by
  induction T using Finset.induction_on_max with
  | empty => simp [div_self (hg ∅)]
  | insert m s hlt ih =>
    have hms : m ∉ s := fun h => lt_irrefl m (hlt m h)
    rw [Finset.prod_insert hms]
    have e1 : (insert m s).filter (· ≤ m) = insert m s := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · exact fun h => h.1
      · rintro (h | h)
        · exact ⟨Or.inl h, h.le⟩
        · exact ⟨Or.inr h, (hlt x h).le⟩
    have e2 : (insert m s).filter (· < m) = s := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h' (h ▸ lt_irrefl x)
        · exact h
      · intro h; exact ⟨Or.inr h, hlt x h⟩
    have hrest : ∀ i ∈ s, g ((insert m s).filter (· ≤ i)) / g ((insert m s).filter (· < i)) =
        g (s.filter (· ≤ i)) / g (s.filter (· < i)) := by
      intro i hi
      have hmi : ¬ m ≤ i := not_le.2 (hlt i hi)
      have hmi' : ¬ m < i := fun h => hmi h.le
      rw [Finset.filter_insert, Finset.filter_insert, if_neg hmi, if_neg hmi']
    rw [Finset.prod_congr rfl hrest, ih, e1, e2]
    field_simp [hg s, hg ∅, hg (insert m s)]

theorem WtS_pos (Φ : Instance n q ℝ) (hΦ : IsPositive Φ) (S : Finset (Fin n))
    (hS : S ⊆ Φ.active) (τ : Fin n → Fin q) :
    0 < WtS Φ.field Φ.interaction Φ.graph S τ := by
  unfold WtS
  apply mul_pos
  · exact Finset.prod_pos (fun u hu => hΦ.1 u (hS hu) _)
  · refine Finset.prod_pos (fun u hu => Finset.prod_pos (fun w hw => ?_))
    split_ifs with h
    · exact (hΦ.2 u (hS hu) w (hS hw) h.2).1 _ _
    · exact one_pos


/-- Numerator of the marginal at `v` as a sum over configurations of `active.erase v`. -/
theorem num_eq (Φ : Instance n q ℝ) (hΦ : IsPositive Φ) (v : Fin n) (hv : v ∈ Φ.active)
    (d c : Fin q) :
    (∑ σ : ({u // u ∈ Φ.active} → Fin q),
      if h : v ∈ Φ.active then (if σ ⟨v, h⟩ = c then weight Φ σ else 0) else 0) =
    Φ.field v c * ∑ π : ({u // u ∈ Φ.active.erase v} → Fin q),
      WtS Φ.field Φ.interaction Φ.graph (Φ.active.erase v) (tot (Φ.active.erase v) d π) *
        ∏ u ∈ neighbors Φ v, Φ.interaction v u c (tot (Φ.active.erase v) d π u) := by
  have h1 : ∀ σ : ({u // u ∈ Φ.active} → Fin q),
      (if h : v ∈ Φ.active then (if σ ⟨v, h⟩ = c then weight Φ σ else 0) else 0) =
      (fun τ : Fin n → Fin q => if τ v = c then
        WtS Φ.field Φ.interaction Φ.graph Φ.active τ else 0) (tot Φ.active d σ) := by
    intro σ
    rw [dif_pos hv, weight_eq Φ d σ]
    simp only [tot, dif_pos hv]
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), sum_split Φ.active v hv d
    (fun τ => if τ v = c then WtS Φ.field Φ.interaction Φ.graph Φ.active τ else 0)]
  simp only [Function.update_self]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Finset.sum_ite_eq' Finset.univ c, if_pos (Finset.mem_univ _)]
  have hsym : ∀ u ∈ Φ.active, Φ.graph.Adj v u → ∀ x y,
      Φ.interaction u v x y = Φ.interaction v u y x := by
    intro u hu hadj x y
    rw [(hΦ.2 u hu v hv hadj.symm).2.1 x y, (hΦ.2 v hv u hu hadj).2.2 x y]
  rw [WtS_update _ _ _ _ v hv hsym, prod_adj_eq Φ v (fun u => Φ.interaction v u c _)]
  ring

/-- Weight of the child instance on a total configuration. -/
theorem WtS_child (Φ : Instance n q ℝ) (v i : Fin n) (a b : Fin q) (τ : Fin n → Fin q) :
    WtS (child Φ v i a b).field Φ.interaction Φ.graph (Φ.active.erase v) τ =
      (∏ u ∈ neighbors Φ v, (if u < i then Φ.interaction v u a (τ u)
        else if i < u then Φ.interaction v u b (τ u) else 1)) *
      WtS Φ.field Φ.interaction Φ.graph (Φ.active.erase v) τ := by
  unfold WtS
  rw [← mul_assoc]
  congr 1
  rw [← prod_mem_eq Φ v, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  show (if u ∈ neighbors Φ v then
      (if u < i then Φ.interaction v u a (τ u) * Φ.field u (τ u)
      else if i < u then Φ.interaction v u b (τ u) * Φ.field u (τ u)
      else Φ.field u (τ u)) else Φ.field u (τ u)) = _
  split_ifs <;> ring

theorem combine (Φ : Instance n q ℝ) (v i : Fin n) (hi : i ∈ neighbors Φ v) (a b c : Fin q)
    (X : Finset (Fin n)) (hX : ∀ u ∈ neighbors Φ v, u ≠ i → (u ∈ X ↔ u < i))
    (hXi : (if i ∈ X then a else b) = c) (τ : Fin n → Fin q) :
    Φ.interaction v i c (τ i) * (∏ u ∈ neighbors Φ v, (if u < i then Φ.interaction v u a (τ u)
        else if i < u then Φ.interaction v u b (τ u) else 1)) =
      ∏ u ∈ neighbors Φ v, Φ.interaction v u (if u ∈ X then a else b) (τ u) := by
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  simp only [lt_irrefl, if_false, one_mul]
  congr 1
  · rw [hXi]
  · refine Finset.prod_congr rfl (fun u hu => ?_)
    have hui : u ≠ i := (Finset.mem_erase.1 hu).1
    have hun : u ∈ neighbors Φ v := Finset.mem_of_mem_erase hu
    rcases lt_or_gt_of_ne hui with h | h
    · rw [if_pos h, if_pos ((hX u hun hui).2 h)]
    · rw [if_neg (not_lt.2 h.le), if_pos h, if_neg (fun h' => absurd ((hX u hun hui).1 h') (not_lt.2 h.le))]

end L32

open L32 in
theorem solution {n q : ℕ} (hq : 0 < q) (Φ : MultiSpinCounting.Positive.Instance n q ℝ)
    (hΦ : MultiSpinCounting.Positive.IsPositive Φ) (v : Fin n) (hv : v ∈ Φ.active) (a b : Fin q) :
    MultiSpinCounting.Positive.marginal Φ v a / MultiSpinCounting.Positive.marginal Φ v b =
      Φ.field v a / Φ.field v b *
      ∏ i ∈ MultiSpinCounting.Positive.neighbors Φ v,
        (∑ k, Φ.interaction v i a k *
          MultiSpinCounting.Positive.marginal (MultiSpinCounting.Positive.child Φ v i a b) i k) /
        (∑ k, Φ.interaction v i b k *
          MultiSpinCounting.Positive.marginal (MultiSpinCounting.Positive.child Φ v i a b) i k) := by
  set d : Fin q := ⟨0, hq⟩
  set S' := Φ.active.erase v
  set N := neighbors Φ v
  have hS' : S' ⊆ Φ.active := Finset.erase_subset v Φ.active
  have hne : ∀ (T : Finset (Fin n)), (Finset.univ : Finset ({u // u ∈ T} → Fin q)).Nonempty :=
    fun T => Finset.univ_nonempty_iff.2 ⟨fun _ => d⟩
  set B : (Fin n → Fin q) → ℝ := fun τ => WtS Φ.field Φ.interaction Φ.graph S' τ
  have hB : ∀ τ, 0 < B τ := fun τ => WtS_pos Φ hΦ S' hS' τ
  set E : Finset (Fin n) → ℝ := fun X => ∑ π : ({u // u ∈ S'} → Fin q),
    B (tot S' d π) * ∏ u ∈ N, Φ.interaction v u (if u ∈ X then a else b) (tot S' d π u)
  have hAN : ∀ u ∈ N, ∀ x y, 0 < Φ.interaction v u x y := by
    intro u hu x y
    rw [mem_neighbors] at hu
    exact (hΦ.2 v hv u hu.1 hu.2).1 x y
  have hE : ∀ X, 0 < E X := by
    intro X
    refine Finset.sum_pos (fun π _ => mul_pos (hB _) (Finset.prod_pos (fun u hu => hAN u hu _ _))) (hne S')
  -- the partition function
  have hZ : 0 < partition Φ := by
    unfold partition
    refine Finset.sum_pos (fun σ _ => ?_) (hne _)
    rw [weight_eq Φ d σ]; exact WtS_pos Φ hΦ _ subset_rfl _
  -- left side
  have hnumA := num_eq Φ hΦ v hv d a
  have hnumB := num_eq Φ hΦ v hv d b
  have hEN : ∀ c, c = a → (∑ π : ({u // u ∈ S'} → Fin q),
      B (tot S' d π) * ∏ u ∈ N, Φ.interaction v u c (tot S' d π u)) = E N := by
    intro c hc; subst hc
    refine Finset.sum_congr rfl (fun π _ => ?_)
    congr 1; refine Finset.prod_congr rfl (fun u hu => ?_); rw [if_pos hu]
  have hE0 : (∑ π : ({u // u ∈ S'} → Fin q),
      B (tot S' d π) * ∏ u ∈ N, Φ.interaction v u b (tot S' d π u)) = E ∅ := by
    refine Finset.sum_congr rfl (fun π _ => ?_)
    congr 1
  have hL : marginal Φ v a / marginal Φ v b = Φ.field v a / Φ.field v b * (E N / E ∅) := by
    unfold marginal
    rw [div_div_div_cancel_right₀ hZ.ne', hnumA, hnumB]
    erw [hEN a rfl, hE0]
    rw [mul_div_mul_comm]
  rw [hL]
  congr 1
  -- right side: each factor
  have hfac : ∀ i ∈ N,
      (∑ k, Φ.interaction v i a k * marginal (child Φ v i a b) i k) /
        (∑ k, Φ.interaction v i b k * marginal (child Φ v i a b) i k) =
      E (N.filter (· ≤ i)) / E (N.filter (· < i)) := by
    intro i hi
    have hiS' : i ∈ (child Φ v i a b).active := neighbors_subset_erase Φ v hi
    have hwc : ∀ σ : ({u // u ∈ (child Φ v i a b).active} → Fin q),
        weight (child Φ v i a b) σ =
          (fun τ : Fin n → Fin q => (∏ u ∈ N, (if u < i then Φ.interaction v u a (τ u)
            else if i < u then Φ.interaction v u b (τ u) else 1)) * B τ)
            (tot (child Φ v i a b).active d σ) := by
      intro σ
      rw [weight_eq _ d σ]
      exact WtS_child Φ v i a b _
    have hZc : 0 < partition (child Φ v i a b) := by
      unfold partition
      refine Finset.sum_pos (fun σ _ => ?_) (hne _)
      rw [hwc σ]
      exact mul_pos (Finset.prod_pos (fun u hu => by
        split_ifs
        · exact hAN u hu _ _
        · exact hAN u hu _ _
        · exact one_pos)) (hB _)
    have hside : ∀ c, ∀ X : Finset (Fin n),
        (∀ u ∈ N, u ≠ i → (u ∈ X ↔ u < i)) → (if i ∈ X then a else b) = c →
        (∑ k, Φ.interaction v i c k * marginal (child Φ v i a b) i k) =
          E X / partition (child Φ v i a b) := by
      intro c X hX hXi
      unfold marginal
      simp only [mul_div_assoc', ← Finset.sum_div]
      congr 1
      simp only [dif_pos hiS', Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      have h2 : ∀ σ : ({u // u ∈ (child Φ v i a b).active} → Fin q),
          (∑ k, if σ ⟨i, hiS'⟩ = k then Φ.interaction v i c k * weight (child Φ v i a b) σ else 0) =
          (fun τ : Fin n → Fin q => Φ.interaction v i c (τ i) *
            ((∏ u ∈ N, (if u < i then Φ.interaction v u a (τ u)
              else if i < u then Φ.interaction v u b (τ u) else 1)) * B τ))
            (tot (child Φ v i a b).active d σ) := by
        intro σ
        rw [Finset.sum_ite_eq Finset.univ, if_pos (Finset.mem_univ _), hwc σ]
        simp only [tot, dif_pos hiS']
      rw [Finset.sum_congr rfl (fun σ _ => h2 σ)]
      rw [sum_congr_set (show (child Φ v i a b).active = S' from rfl) d
        (fun τ : Fin n → Fin q => Φ.interaction v i c (τ i) *
            ((∏ u ∈ N, (if u < i then Φ.interaction v u a (τ u)
              else if i < u then Φ.interaction v u b (τ u) else 1)) * B τ))]
      refine Finset.sum_congr rfl (fun π _ => ?_)
      rw [← mul_assoc, combine Φ v i hi a b c X hX hXi]
      ring
    rw [hside a (N.filter (· ≤ i)) (fun u _ hui => by
          simp only [Finset.mem_filter]; constructor
          · rintro ⟨_, h⟩; exact lt_of_le_of_ne h hui
          · intro h; exact ⟨by assumption, h.le⟩)
        (by simp [hi]),
      hside b (N.filter (· < i)) (fun u _ hui => by
          simp only [Finset.mem_filter]; constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨by assumption, h⟩)
        (by simp)]
    exact div_div_div_cancel_right₀ hZc.ne' _ _
  rw [Finset.prod_congr rfl hfac]
  exact (telescope N E (fun s => (hE s).ne')).symm
