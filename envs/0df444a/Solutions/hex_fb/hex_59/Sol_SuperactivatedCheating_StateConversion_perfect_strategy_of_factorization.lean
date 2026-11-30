-- Prove2me | solution 1 for SuperactivatedCheating.StateConversion.perfect_strategy_of_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:01:07.414591+00:00
-- url     : https://prove2.me/submissions/3806af3a-0f55-4c50-82dd-ed58aa1314a4

import Mathlib
import Definitions.hex_05.hex_9d.Def_SuperactivatedCheating_StateConversion_GameSC

open scoped Matrix ComplexConjugate

namespace PerfD
open SuperactivatedCheating.StateConversion

theorem exists_equiv_fiber {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → γ) (g : β → γ)
    (h : ∀ y, Fintype.card {a // f a = y} = Fintype.card {b // g b = y}) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  let e : α ≃ β := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun y => Fintype.equivOfCardEq (h y)).trans
      (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a => (Fintype.equivOfCardEq (h (f a)) ⟨a, rfl⟩).2⟩

theorem card_nonzero_fiber {I : Type*} [Fintype I] (u : I → ℝ) (y : ℝ) :
    Fintype.card {a : {i // u i ≠ 0} // u a.1 = y} =
      Multiset.count y ((Finset.univ.val.map u).filter (· ≠ 0)) := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun i => u i ≠ 0)
    (fun i => u i = y))]
  rw [Multiset.count_filter]
  by_cases hy : y = 0
  · subst hy
    simp only [ne_eq, not_true_eq_false, if_false]
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => x.2.1 x.2.2⟩
  · rw [if_pos hy, Multiset.count_map, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro i _
    constructor
    · rintro ⟨_, h⟩; exact h.symm
    · intro h; exact ⟨fun h0 => hy (h.trans h0), h.symm⟩

theorem exists_equiv_nonzero {I K : Type*} [Fintype I] [Fintype K] (u : I → ℝ) (v : K → ℝ)
    (h : EqUpToPerm u v) :
    ∃ e : {i // u i ≠ 0} ≃ {k // v k ≠ 0}, ∀ a, v (e a).1 = u a.1 := by
  classical
  apply exists_equiv_fiber (fun a : {i // u i ≠ 0} => u a.1) (fun b : {k // v k ≠ 0} => v b.1)
  intro y
  rw [card_nonzero_fiber u y, card_nonzero_fiber v y]
  unfold EqUpToPerm at h
  rw [h]

theorem mul_pure {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (ψ : ι → ℂ) :
    K * pureState ψ * Kᴴ = pureState (K *ᵥ ψ) := by
  ext o o'
  simp only [Matrix.mul_apply, pureState, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, map_sum, Finset.mul_sum, map_mul,
    RCLike.star_def]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem main {I J R : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] [Unique R]
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : IsProbVec q)
    {d : ℕ} (r : Fin d → ℝ) (hr : IsProbVec r) (h : EqUpToPerm p (vtensor q r)) :
    ∃ S : LocalStrategy I I J J,
      outputState (fun x : I × I × R => if x.1 = x.2.1 then (Real.sqrt (p x.1) : ℂ) else 0) S =
        pureState (fun x : J × J × R => if x.1 = x.2.1 then (Real.sqrt (q x.1) : ℂ) else 0) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_nonzero p (vtensor q r) h
  have hJ : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    have := hq.2
    simp at this
  obtain ⟨j0⟩ := hJ
  set N := Fintype.card I
  let f : I → J × Fin (d + N) := fun i =>
    if hi : p i ≠ 0 then ((e ⟨i, hi⟩).1.1, Fin.castAdd N (e ⟨i, hi⟩).1.2)
    else (j0, Fin.natAdd d (Fintype.equivFin I i))
  have finj : Function.Injective f := by
    intro i i' hii'
    simp only [f] at hii'
    split_ifs at hii' with h1 h2 h2
    · obtain ⟨hj, hm⟩ := Prod.mk.inj hii'
      have h3 : (e ⟨i, h1⟩).1 = (e ⟨i', h2⟩).1 := Prod.ext hj (Fin.castAdd_injective _ _ hm)
      have h4 := e.injective (Subtype.ext h3)
      exact congrArg Subtype.val h4
    · have := congrArg (fun x => (x.2 : ℕ)) hii'
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := ((e ⟨i, h1⟩).1.2).isLt
      omega
    · have := congrArg (fun x => (x.2 : ℕ)) hii'
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := ((e ⟨i', h2⟩).1.2).isLt
      omega
    · have := congrArg (fun x => (x.2 : ℕ)) hii'
      simp only [Fin.val_natAdd] at this
      exact (Fintype.equivFin I).injective (Fin.ext (by omega))
  let E : Fin (d + N) → Matrix J I ℂ := fun m => Matrix.of fun j i => if f i = (j, m) then 1 else 0
  have hE : QAlgorithms.IsKrausFamily E := by
    unfold QAlgorithms.IsKrausFamily
    ext i i'
    simp only [E, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Prod.mk.eta]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    by_cases hii : i = i'
    · subst hii; simp
    · rw [if_neg (fun h' => hii (finj h').symm), if_neg hii]
  -- padded r
  let r' : Fin (d + N) → ℝ := fun m => if hm : (m : ℕ) < d then r ⟨m, hm⟩ else 0
  have hr'0 : ∀ m, 0 ≤ r' m := by
    intro m; simp only [r']; split_ifs
    · exact hr.1 _
    · exact le_refl _
  have hr'sum : ∑ m, r' m = 1 := by
    rw [Fin.sum_univ_add]
    simp only [r', Fin.val_castAdd, Fin.val_natAdd, Fin.is_lt, dif_pos]
    simp only [show ∀ x : Fin N, ¬ (d + (x : ℕ) < d) from fun x => by omega, dite_false,
      Finset.sum_const_zero, add_zero, Fin.eta]
    exact hr.2
  -- column sums
  have hS : ∀ j m, ∑ i, (if f i = (j, m) then (1 : ℂ) else 0) * (Real.sqrt (p i) : ℂ) =
      (Real.sqrt (q j) : ℂ) * (Real.sqrt (r' m) : ℂ) := by
    intro j m
    by_cases hA : ∃ i0, f i0 = (j, m) ∧ p i0 ≠ 0
    · obtain ⟨i0, hf0, hp0⟩ := hA
      rw [Finset.sum_eq_single i0]
      · rw [if_pos hf0, one_mul]
        have hf1 : f i0 = ((e ⟨i0, hp0⟩).1.1, Fin.castAdd N (e ⟨i0, hp0⟩).1.2) := by
          simp only [f, dif_pos hp0]
        rw [hf1] at hf0
        obtain ⟨hj, hm⟩ := Prod.mk.inj hf0
        have hpe := he ⟨i0, hp0⟩
        simp only [vtensor] at hpe
        have hr'm : r' m = r (e ⟨i0, hp0⟩).1.2 := by
          subst hm; simp [r']
        rw [hr'm, ← hj, ← hpe, Real.sqrt_mul (hq.1 _)]
        push_cast; first | rfl | simp
      · intro i _ hi
        rw [if_neg]
        · simp
        · intro hfi; exact hi (finj (hfi.trans hf0.symm))
      · intro h; exact absurd (Finset.mem_univ i0) h
    · push Not at hA
      rw [Finset.sum_eq_zero]
      · by_cases hm : (m : ℕ) < d
        · have hr'm : r' m = r ⟨m, hm⟩ := by simp [r', hm]
          rw [hr'm]
          by_cases hqr : q j * r ⟨m, hm⟩ = 0
          · rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hq.1 _), hqr]; simp
          · exfalso
            let a := e.symm ⟨(j, ⟨m, hm⟩), hqr⟩
            have hea : e a = ⟨(j, ⟨m, hm⟩), hqr⟩ := by simp [a]
            have hfa : f a.1 = (j, m) := by
              simp only [f, dif_pos a.2]
              have : (⟨a.1, a.2⟩ : {i // p i ≠ 0}) = a := rfl
              rw [this, hea]
              ext <;> simp
            exact a.2 (hA a.1 hfa)
        · have : r' m = 0 := by simp [r', hm]
          rw [this]; simp
      · intro i _
        split_ifs with hfi
        · rw [hA i hfi]; simp
        · simp
  have hW : ∀ (m m' : Fin (d + N)) (o : J × J × R),
      (tensorKraus R (E m) (E m') *ᵥ
        (fun x : I × I × R => if x.1 = x.2.1 then (Real.sqrt (p x.1) : ℂ) else 0)) o =
      if m = m' then (Real.sqrt (r' m) : ℂ) *
        (if o.1 = o.2.1 then (Real.sqrt (q o.1) : ℂ) else 0) else 0 := by
    intro m m' o
    simp only [Matrix.mulVec, dotProduct, tensorKraus, Matrix.of_apply, E]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Subsingleton.elim o.2.2 default, if_true,
      mul_one]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hc : m = m' ∧ o.1 = o.2.1
    · obtain ⟨h1, h2⟩ := hc
      subst h1
      rw [if_pos rfl, if_pos h2, ← h2, mul_comm _ (Real.sqrt (q o.1) : ℂ), ← hS]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · have : (if m = m' then if o.1 = o.2.1 then (Real.sqrt (r' m) : ℂ) * Real.sqrt (q o.1)
          else 0 else 0) = 0 := by
        split_ifs with h1 h2 <;> first | rfl | exact (hc ⟨h1, h2⟩).elim
      rw [this]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h1 h2 <;> try simp
      exact (hc ⟨(Prod.mk.inj (h2.symm.trans h1)).2, (Prod.mk.inj (h2.symm.trans h1)).1⟩).elim
  refine ⟨⟨d + N, d + N, E, E, hE, hE⟩, ?_⟩
  unfold outputState QAlgorithms.krausApply
  simp only [mul_pure]
  ext o o'
  simp only [Matrix.sum_apply, pureState, Matrix.of_apply]
  simp only [hW]
  generalize (if o.1 = o.2.1 then (Real.sqrt (q o.1) : ℂ) else 0) = A
  generalize (if o'.1 = o'.2.1 then (Real.sqrt (q o'.1) : ℂ) else 0) = B
  rw [Fintype.sum_prod_type]
  simp only [apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hm : ∀ m, (Real.sqrt (r' m) : ℂ) * A * (starRingEnd ℂ) ((Real.sqrt (r' m) : ℂ) * B) =
      (r' m : ℂ) * (A * (starRingEnd ℂ) B) := by
    intro m
    have : (Real.sqrt (r' m) : ℂ) * Real.sqrt (r' m) = r' m := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr'0 m)]
    rw [map_mul, Complex.conj_ofReal]
    linear_combination (A * (starRingEnd ℂ) B) * this
  rw [Finset.sum_congr rfl fun m _ => hm m, ← Finset.sum_mul, ← Complex.ofReal_sum, hr'sum,
    Complex.ofReal_one, one_mul]

end PerfD

open SuperactivatedCheating.StateConversion in
theorem solution {I J R : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] [Unique R]
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : IsProbVec q)
    {d : ℕ} (r : Fin d → ℝ) (hr : IsProbVec r) (h : EqUpToPerm p (vtensor q r)) :
    ∃ S : LocalStrategy I I J J,
      outputState (fun x : I × I × R => if x.1 = x.2.1 then (Real.sqrt (p x.1) : ℂ) else 0) S =
        pureState (fun x : J × J × R => if x.1 = x.2.1 then (Real.sqrt (q x.1) : ℂ) else 0) :=
  PerfD.main p q hp hq r hr h
