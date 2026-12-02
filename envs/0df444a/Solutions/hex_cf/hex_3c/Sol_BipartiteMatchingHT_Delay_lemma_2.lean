-- Prove2me | solution 1 for BipartiteMatchingHT.Delay.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T14:34:57.40579+00:00
-- url     : https://prove2.me/submissions/d428b020-462b-4874-9c86-0321e7b7bb95

import Definitions.hex_aa.hex_0f.Def_BipartiteMatchingHT_Delay_Queue
import Definitions.hex_6d.hex_bf.Def_BipartiteMatchingHT_Delay_Components

open BipartiteMatchingHT.Delay Finset
open scoped BigOperators

namespace QueueCertificate
variable {n m : ℕ} {D : Model n m}
private abbrev V (n m : ℕ) := Fin n ⊕ Fin m
private def unitAt {α : Type} [DecidableEq α] (u v : α) : ℝ := if u = v then 1 else 0

/-- A nonnegative compatible flow at scale t, with one unit of boundary from u to v.
When marked, it uses an edge absent from every nominal saturated flow. -/
private structure Bridge (D : Model n m) (u v : V n m) (marked : Prop) where
  t : ℝ
  f : Fin n → Fin m → ℝ
  t0 : 0 ≤ t
  nn : ∀ i j, 0 ≤ f i j
  off : ∀ i j, ¬D.edge i j → f i j = 0
  row : ∀ i, ∑ j, f i j = t * D.nominal i + unitAt (.inl i) u - unitAt (.inl i) v
  col : ∀ j, ∑ i, f i j = t * D.service j + unitAt (.inr j) v - unitAt (.inr j) u
  hit : marked → ∃ i j, ¬D.residual i j ∧ 0 < f i j

private def idle (u : V n m) : Bridge D u u False where
  t := 0
  f := fun _ _ => 0
  t0 := le_rfl
  nn := by simp
  off := by simp
  row := by simp
  col := by simp
  hit := False.elim

private def join {u v w : V n m} {P Q R : Prop} (a : Bridge D u v P) (b : Bridge D v w Q)
    (h : R → P ∨ Q) : Bridge D u w R where
  t := a.t + b.t
  f := fun i j => a.f i j + b.f i j
  t0 := add_nonneg a.t0 b.t0
  nn i j := add_nonneg (a.nn i j) (b.nn i j)
  off i j hn := by simp [a.off i j hn, b.off i j hn]
  row i := by rw [sum_add_distrib, a.row, b.row]; ring
  col j := by rw [sum_add_distrib, a.col, b.col]; ring
  hit hr := by
    rcases h hr with hp | hq
    · obtain ⟨i,j,hn,hi⟩ := a.hit hp; exact ⟨i,j,hn,add_pos_of_pos_of_nonneg hi (b.nn i j)⟩
    · obtain ⟨i,j,hn,hi⟩ := b.hit hq; exact ⟨i,j,hn,add_pos_of_nonneg_of_pos (a.nn i j) hi⟩

private def entry (i : Fin n) (j : Fin m) (x : Fin n) (y : Fin m) : ℝ :=
  if i = x then (if j = y then 1 else 0) else 0

private theorem entry_row (i : Fin n) (j : Fin m) (x : Fin n) :
    ∑ y, entry i j x y = if x = i then 1 else 0 := by by_cases h : i = x <;> simp_all [entry, eq_comm]
private theorem entry_col (i : Fin n) (j : Fin m) (y : Fin m) :
    ∑ x, entry i j x y = if y = j then 1 else 0 := by simp [entry, eq_comm]

private def forward (i : Fin n) (j : Fin m) (he : D.edge i j) {P : Prop} (hp : P → ¬D.residual i j) :
    Bridge D (.inl i) (.inr j) P where
  t := 0
  f := entry i j
  t0 := le_rfl
  nn := by intro x y; unfold entry; split_ifs <;> norm_num
  off := by intro x y hn; unfold entry; split_ifs <;> subst_vars <;> simp_all
  row := by intro x; simp [entry_row, unitAt]
  col := by intro y; simp [entry_col, unitAt]
  hit h := ⟨i,j,hp h,by simp [entry]⟩

private theorem back (i : Fin n) (j : Fin m) (hr : D.residual i j) : Nonempty (Bridge D (.inr j) (.inl i) False) := by
  obtain ⟨f, hf, hp⟩ := hr
  have hrw (x) : ∑ y, f x y = D.nominal x := by simpa [Model.network] using hf.2.1 x
  have hcl (y) : ∑ x, f x y = D.service y := hf.2.2 y
  have he : D.edge i j := by by_contra h; have := hf.1.2.1 i j h; linarith
  refine ⟨{ t := (f i j)⁻¹, f := fun x y => (f i j)⁻¹ * f x y - entry i j x y,
            t0 := inv_nonneg.mpr hp.le, nn := ?_, off := ?_, row := ?_, col := ?_, hit := False.elim }⟩
  · intro x y; by_cases hi : i = x <;> by_cases hj : j = y <;> subst_vars <;>
      simp_all [entry, hp.ne', mul_nonneg (inv_nonneg.mpr hp.le) (hf.1.1 _ _)]
  · intro x y hn; have hz := hf.1.2.1 x y hn
    change f x y = 0 at hz
    simp only [hz, mul_zero, zero_sub, neg_eq_zero, entry]; split_ifs <;> subst_vars <;> simp_all
  · intro x; rw [sum_sub_distrib, ← mul_sum, hrw, entry_row]; simp [unitAt]
  · intro y; rw [sum_sub_distrib, ← mul_sum, hcl, entry_col]; simp [unitAt]

private theorem within {u v : V n m} (eq : (residualGraph D).connectedComponentMk u = (residualGraph D).connectedComponentMk v) :
    Nonempty (Bridge D u v False) := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact eq
  clear eq
  induction p with
  | nil => exact ⟨idle _⟩
  | @cons u v w e _ ih =>
    have step : Nonempty (Bridge D u v False) := by
      cases u with
      | inl i => cases v with
        | inl i' => exact False.elim e
        | inr j =>
          change D.residual i j at e
          obtain ⟨f,hf,hp⟩ := e
          have he : D.edge i j := by by_contra h; have := hf.1.2.1 i j h; linarith
          exact ⟨forward i j he False.elim⟩
      | inr j => cases v with
        | inr j' => exact False.elim e
        | inl i => exact back i j e
    obtain ⟨s⟩ := step; obtain ⟨b⟩ := ih
    exact ⟨join s b False.elim⟩

private theorem arc {k l : Component D} (e : componentArc D k l) {u v : V n m}
    (hu : (residualGraph D).connectedComponentMk u = k) (hv : (residualGraph D).connectedComponentMk v = l) :
    Nonempty (Bridge D u v True) := by
  classical
  obtain ⟨i,hi,j,hj,he,hn⟩ := e
  have eqi : customerComponent D i = k := (mem_filter.mp hi).2
  have eqj : serverComponent D j = l := (mem_filter.mp hj).2
  obtain ⟨a⟩ := within (D := D) (hu.trans eqi.symm)
  obtain ⟨b⟩ := within (D := D) (eqj.trans hv.symm)
  exact ⟨join (join a (forward i j he (P := True) (fun _ => hn)) (R := True) Or.inr) b Or.inl⟩

private theorem path {k l : Component D} (p : Relation.TransGen (componentArc D) k l) :
    ∀ {u v : V n m}, (residualGraph D).connectedComponentMk u = k → (residualGraph D).connectedComponentMk v = l → Nonempty (Bridge D u v True) := by
  induction p with
  | single h => exact fun hu hv => arc h hu hv
  | @tail l z _ e ih =>
    intro u v hu hv
    obtain ⟨w,hw⟩ := l.exists_rep
    obtain ⟨a⟩ := ih hu hw
    obtain ⟨b⟩ := arc e hw hv
    exact ⟨join a b Or.inl⟩

private theorem impossible {u : V n m} (b : Bridge D u u True) : False := by
  obtain ⟨i,j,hn,hpos⟩ := b.hit trivial
  have row (x) : ∑ y, b.f x y = b.t * D.nominal x := by simpa using b.row x
  have col (y) : ∑ x, b.f x y = b.t * D.service y := by simpa using b.col y
  have ht : 0 < b.t := by
    have := (single_le_sum (fun y _ => b.nn i y) (mem_univ j)).trans_eq (row i)
    by_contra! hz; linarith [mul_nonpos_of_nonpos_of_nonneg hz (D.nominal_pos i).le]
  let f x y := (b.t)⁻¹ * b.f x y
  have hr (x) : ∑ y, f x y = (D.network 1).supply x := by simp [f, ← mul_sum, row, ht.ne', Model.network]
  have hc (y) : ∑ x, f x y = (D.network 1).capacity y := by simp [f, ← mul_sum, col, ht.ne', Model.network]
  exact hn ⟨f, ⟨⟨fun x y => mul_nonneg (inv_nonneg.mpr ht.le) (b.nn x y), fun x y h => by simp [f, b.off x y h], fun x => (hr x).le, fun y => (hc y).le⟩, hr, hc⟩, mul_pos (inv_pos.mpr ht) hpos⟩

end QueueCertificate

open QueueCertificate in
theorem solution {n m : ℕ} (D : Model n m) (_hD : Admissible D) :
    ∀ k, ¬ Relation.TransGen (componentArc D) k k := by
  intro k p
  obtain ⟨u,hu⟩ := k.exists_rep
  obtain ⟨b⟩ := path p hu hu
  exact impossible b
