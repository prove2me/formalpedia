-- Prove2me | solution 1 for OnlineListLabeling.lemma13_rankShifting
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:34:12.628958+00:00
-- url     : https://prove2.me/submissions/0df8ea2a-5437-41da-b862-de4b2db22b5f

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

open OnlineListLabeling

private theorem rankLeSlot {m n : ℕ} (a : Layout m n) (i : Fin n) : i.val ≤ (a i).val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
          have h : (a i.castSucc).val < (a i.succ).val :=
            a.strictMono Fin.castSucc_lt_succ
          change i.val + 1 ≤ (a i.succ).val
          exact (Nat.add_le_add_right ih 1).trans h

private theorem slotLeRankOffset {m n : ℕ} (a : Layout m n) (i : Fin n) :
    (a i).val + n ≤ m + i.val := by
  let rev : Layout m n := OrderEmbedding.ofStrictMono (fun j => (a j.rev).rev) fun _ _ hj =>
    Fin.rev_lt_rev.mpr (a.strictMono (Fin.rev_lt_rev.mpr hj))
  have h := rankLeSlot rev i.rev
  change i.rev.val ≤ (a i.rev.rev).rev.val at h
  simp only [Fin.rev_rev, Fin.val_rev] at h
  have hi := i.isLt
  have ha := (a i).isLt
  omega

private def windowRank {m n : ℕ} (q : Fin (m + 1)) (i : Fin n) : Fin (m + n) :=
  ⟨q.val + i.val, by have := q.isLt; have := i.isLt; omega⟩

private theorem windowRankInjective {m n : ℕ} (q : Fin (m + 1)) :
    Function.Injective (windowRank (n := n) q) := by
  intro i j h
  have hval := congrArg Fin.val h
  change q.val + i.val = q.val + j.val at hval
  exact Fin.ext (Nat.add_left_cancel hval)

private def cropLayout {m n : ℕ} (q : Fin (m + 1)) (a : Layout (2 * m) (m + n)) :
    Layout m n := by
  have hlow (i : Fin n) : q.val ≤ (a (windowRank q i)).val := by
    have h := rankLeSlot a (windowRank q i)
    change q.val + i.val ≤ _ at h
    omega
  refine OrderEmbedding.ofStrictMono (fun i => ⟨(a (windowRank q i)).val - q.val, ?_⟩) ?_
  · have h := slotLeRankOffset a (windowRank q i)
    change (a (windowRank q i)).val + (m + n) ≤ 2 * m + (q.val + i.val) at h
    have hi := i.isLt
    omega
  · intro i j hij
    have hij' : (windowRank q i) < (windowRank q j) := Nat.add_lt_add_left hij _
    have h : (a (windowRank q i)).val < (a (windowRank q j)).val := a.strictMono hij'
    have hlowi := hlow i
    change (a (windowRank q i)).val - q.val < (a (windowRank q j)).val - q.val
    omega

private def cropLayoutPair {m n : ℕ} (q : Fin (m + 1))
    (a : Layout (2 * m) (m + n) × Layout (2 * m) (m + n + 1)) :
    Layout m n × Layout m (n + 1) :=
  (cropLayout q a.1, cropLayout q a.2)

private theorem shiftedSurvivor {m n : ℕ} (q : Fin (m + 1)) (r : Fin (n + 1)) (i : Fin n) :
    windowRank q (r.succAbove i) = (liftedRank q r).succAbove (windowRank q i) := by
  by_cases h : i.castSucc < r
  · have h' : (windowRank q i).castSucc < liftedRank q r := Nat.add_lt_add_left h _
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h']
    rfl
  · have hle : r ≤ i.castSucc := le_of_not_gt h
    have h' : liftedRank q r ≤ (windowRank q i).castSucc := Nat.add_le_add_left hle _
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ h']
    exact Fin.ext (by simp only [windowRank, Fin.val_succ]; omega)

private theorem cropEditCost {m n : ℕ} (q : Fin (m + 1)) (r : Fin (n + 1))
    (a : Layout (2 * m) (m + n) × Layout (2 * m) (m + n + 1)) :
    editCost r (cropLayoutPair q a).1.slots (cropLayoutPair q a).2.slots ≤
      editCost (liftedRank q r) a.1.slots a.2.slots := by
  classical
  unfold editCost
  apply Nat.add_le_add_left
  apply Finset.card_le_card_of_injOn (windowRank q) _ (windowRankInjective q).injOn
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro hstay
  apply hi
  change a.1.slots (windowRank (m := m) (n := n) q i) - q.val =
    a.2.slots (windowRank (m := m) (n := n + 1) q (r.succAbove i)) - q.val
  rw [shiftedSurvivor, hstay]

private noncomputable def shiftedMarginal {m ceiling : ℕ}
    (A : HistoryIndependent (2 * m) (m + ceiling)) (n : ℕ) (hn : n ≤ ceiling) :
    PMF (Layout m n) :=
  (PMF.uniformOfFintype (Fin (m + 1))).bind fun q =>
    (A.marginal (m + n) (by omega)).map (cropLayout q)

private noncomputable def shiftedCoupling {m ceiling : ℕ}
    (A : HistoryIndependent (2 * m) (m + ceiling)) (n : ℕ) (hn : n + 1 ≤ ceiling)
    (r : Fin (n + 1)) :
    Coupling (shiftedMarginal A n ((Nat.le_succ n).trans hn)) (shiftedMarginal A (n + 1) hn) where
  joint := (PMF.uniformOfFintype (Fin (m + 1))).bind fun q =>
    (A.deletion (m + n) (by omega) (liftedRank q r)).joint.map (cropLayoutPair q)
  fst_law := by
    unfold shiftedMarginal
    rw [PMF.map_bind]
    congr 1
    funext q
    let c := A.deletion (m + n) (by omega) (liftedRank q r)
    change (c.joint.map (cropLayoutPair q)).map Prod.fst = _
    rw [PMF.map_comp]
    change c.joint.map (cropLayout q ∘ Prod.fst) = _
    rw [← PMF.map_comp, c.fst_law]
  snd_law := by
    unfold shiftedMarginal
    rw [PMF.map_bind]
    congr 1
    funext q
    let c := A.deletion (m + n) (by omega) (liftedRank q r)
    change (c.joint.map (cropLayoutPair q)).map Prod.snd = _
    rw [PMF.map_comp]
    change c.joint.map (cropLayout (m := m) (n := n + 1) q ∘ Prod.snd) = _
    rw [← PMF.map_comp]
    exact congrArg (fun p : PMF (Layout (2 * m) (m + n + 1)) =>
      p.map (cropLayout (m := m) (n := n + 1) q)) c.snd_law

private theorem expectationMap {α β : Type} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    expectation (p.map g) f = expectation p (f ∘ g) := by
  classical
  unfold expectation
  simp only [PMF.map_apply, tsum_fintype]
  have hfinite (b : β) (a : α) : (if b = g a then p a else 0) ≠ ⊤ := by
    split <;> simp [PMF.apply_ne_top]
  simp_rw [ENNReal.toReal_sum (fun a _ => hfinite _ a), Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [apply_ite, Finset.sum_ite_eq']

private theorem expectationBind {α β : Type} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → PMF β) (f : β → ℝ) :
    expectation (p.bind g) f = expectation p (fun a => expectation (g a) f) := by
  unfold expectation
  simp only [PMF.bind_apply, tsum_fintype]
  have hfinite (b : β) (a : α) : p a * g a b ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp_rw [ENNReal.toReal_sum (fun a _ => hfinite _ a), ENNReal.toReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, Finset.mul_sum]

private theorem uniformExpectation {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expectation (PMF.uniformOfFintype α) f = mean f := by
  simp only [expectation, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, mean, div_eq_mul_inv]
  exact mul_comm _ _

private theorem expectationMono {α : Type} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : expectation p f ≤ expectation p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

private theorem meanLiftedLeSum {m n : ℕ} (r : Fin (n + 1)) (f : Fin (m + n + 1) → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    mean (fun q => f (liftedRank q r)) ≤ (∑ j, f j) / (m + 1) := by
  classical
  have hinj : Function.Injective (fun q : Fin (m + 1) => liftedRank q r) := by
    intro q q' h
    have hv := congrArg Fin.val h
    change q.val + r.val = q'.val + r.val at hv
    exact Fin.ext (Nat.add_right_cancel hv)
  unfold mean
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_image hinj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hf j

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m ceiling : ℕ) (A : HistoryIndependent (2 * m) (m + ceiling)), A.symmetric →
        ∃ B : HistoryIndependent m ceiling, B.symmetric ∧
          (∀ n h r, (B.insertion n h r).joint.map toRawPair = shiftedLawOf A h r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ ceiling) (r : Fin (n + 1)),
            B.deleteCost h r ≤ C *
              (∑ j : Fin (m + n + 1), A.deleteCost (n := m + n) (by omega) j) / (m + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  intro m ceiling A _
  let B : HistoryIndependent m ceiling :=
    ⟨shiftedMarginal A, shiftedCoupling A, shiftedCoupling A⟩
  refine ⟨B, fun _ _ _ => rfl, ?_, ?_⟩
  · intro n hn r
    change ((PMF.uniformOfFintype (Fin (m + 1))).bind fun q =>
      (A.deletion (m + n) (by omega) (liftedRank q r)).joint.map (cropLayoutPair q)).map
        toRawPair = _
    simp only [shiftedLawOf, PMF.map_bind, PMF.map_comp]
    rfl
  · intro n hn r
    simp only [one_mul]
    have hbig : m + n + 1 ≤ m + ceiling := by omega
    let f : Fin (m + n + 1) → ℝ := fun j => A.deleteCost hbig j
    let g : Layout m n × Layout m (n + 1) → ℝ := fun (a, b) => editCost r a.slots b.slots
    let J := fun q : Fin (m + 1) => (A.deletion (m + n) hbig (liftedRank q r)).joint
    have hf (j) : 0 ≤ f j := by
      unfold f HistoryIndependent.deleteCost expectation
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hpoint (q : Fin (m + 1)) :
        expectation ((J q).map (cropLayoutPair q)) g ≤ f (liftedRank q r) := by
      rw [expectationMap]
      apply expectationMono
      intro a
      change (editCost r (cropLayoutPair q a).1.slots (cropLayoutPair q a).2.slots : ℝ) ≤
        (editCost (liftedRank q r) a.1.slots a.2.slots : ℝ)
      exact_mod_cast cropEditCost q r a
    change expectation ((PMF.uniformOfFintype (Fin (m + 1))).bind fun q =>
      (J q).map (cropLayoutPair q)) g ≤ (∑ j, f j) / (m + 1)
    rw [expectationBind, uniformExpectation]
    apply le_trans _ (meanLiftedLeSum r f hf)
    unfold mean
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => hpoint q) (by positivity)
