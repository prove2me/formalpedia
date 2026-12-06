-- Prove2me | solution 1 for OpenProblems.QEDE018.WindowCount.almostCommutingPairs_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:45:01.592712+00:00
-- url     : https://prove2.me/submissions/9624d28b-d802-4e51-b177-01880259e595

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
noncomputable section

private theorem profile_card_mul_le_sum (s : Multiset ℕ) (b : ℕ)
    (h : ∀ a ∈ s, b ≤ a) : s.card * b ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul]
    omega

private abbrev CycleProfile (m : ℕ) :=
  {s : Multiset ℕ // s.sum ≤ m ∧ ∀ a ∈ s, 0 < a}

private def profileLarge {m : ℕ} (p : CycleProfile m) : Multiset ℕ :=
  p.1.filter (fun a => Nat.sqrt m < a)

private theorem profileLarge_card {m : ℕ} (p : CycleProfile m) :
    (profileLarge p).card ≤ Nat.sqrt m := by
  have hsum : (profileLarge p).sum ≤ m := by
    have h := congrArg Multiset.sum (Multiset.filter_add_not
      (fun a : ℕ => Nat.sqrt m < a) p.1)
    rw [Multiset.sum_add] at h
    change (profileLarge p).sum + _ = _ at h
    omega
  have hmul := profile_card_mul_le_sum (profileLarge p) (Nat.sqrt m + 1)
    (fun a ha => Nat.succ_le_of_lt ((Multiset.mem_filter.mp ha).2))
  by_contra h
  have h' : Nat.sqrt m + 1 ≤ (profileLarge p).card := by omega
  have := Nat.mul_le_mul_right (Nat.sqrt m + 1) h'
  have hsq : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  omega

private def profileSorted {m : ℕ} (p : CycleProfile m) : List ℕ :=
  (profileLarge p).sort (· ≤ ·)

private theorem profileSorted_length {m : ℕ} (p : CycleProfile m) :
    (profileSorted p).length ≤ Nat.sqrt m := by
  rw [profileSorted, Multiset.length_sort]
  exact profileLarge_card p

private def profilePadded {m : ℕ} (p : CycleProfile m) : List ℕ :=
  profileSorted p ++ List.replicate (Nat.sqrt m - (profileSorted p).length) 0

private theorem profilePadded_length {m : ℕ} (p : CycleProfile m) :
    (profilePadded p).length = Nat.sqrt m := by
  rw [profilePadded, List.length_append, List.length_replicate]
  exact Nat.add_sub_of_le (profileSorted_length p)

private theorem profilePadded_mem_le {m : ℕ} (p : CycleProfile m) {a : ℕ}
    (ha : a ∈ profilePadded p) : a ≤ m := by
  rcases List.mem_append.mp ha with ha | ha
  · have hm := ((Multiset.mem_sort _).mp ha)
    exact (Multiset.le_sum_of_mem ((Multiset.mem_filter.mp hm).1)).trans p.2.1
  · have := (List.mem_replicate.mp ha).2
    omega

private theorem profilePadded_filter {m : ℕ} (p : CycleProfile m) :
    (profilePadded p).filter (fun a => decide (Nat.sqrt m < a)) = profileSorted p := by
  rw [profilePadded, List.filter_append, List.filter_replicate]
  have h : (profileSorted p).filter (fun a => decide (Nat.sqrt m < a)) = profileSorted p := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true ((Multiset.mem_filter.mp ((Multiset.mem_sort _).mp ha)).2)
  simp only [h, Nat.not_lt_zero, decide_false, Bool.false_eq_true, if_false, List.append_nil]

/-- Record small-part multiplicities and list the larger parts in increasing order, padded by zeros. -/
private def profileEncode {m : ℕ} (p : CycleProfile m) :
    (Fin (Nat.sqrt m) → Fin (m + 1)) × (Fin (Nat.sqrt m) → Fin (m + 1)) :=
  (fun i => ⟨p.1.count (i.val + 1), by
    have hc := Multiset.count_le_card (i.val + 1) p.1
    have hs := profile_card_mul_le_sum p.1 1 (fun a ha => p.2.2 a ha)
    simp only [mul_one] at hs
    omega⟩,
  fun i => ⟨(profilePadded p)[i.val]'(by rw [profilePadded_length]; exact i.isLt), by
    have hm := profilePadded_mem_le p (List.getElem_mem (l := profilePadded p)
      (n := i.val) (by rw [profilePadded_length]; exact i.isLt))
    omega⟩)

private theorem profileEncode_injective (m : ℕ) :
    Function.Injective (@profileEncode m) := by
  intro p q h
  have hpq : profilePadded p = profilePadded q := by
    apply List.ext_getElem
    · rw [profilePadded_length, profilePadded_length]
    · intro i hp _
      let j : Fin (Nat.sqrt m) := ⟨i, by rwa [profilePadded_length] at hp⟩
      have he := congrArg (fun x => (x.2 j).val) h
      exact he
  have hs : profileSorted p = profileSorted q := by
    simpa only [profilePadded_filter] using
      congrArg (List.filter (fun a : ℕ => decide (Nat.sqrt m < a))) hpq
  have hl : profileLarge p = profileLarge q := by
    simpa only [profileSorted, Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) hs
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro a
  by_cases ha : Nat.sqrt m < a
  · simpa only [profileLarge, Multiset.count_filter_of_pos ha] using congrArg (Multiset.count a) hl
  · by_cases hz : a = 0
    · subst a
      have hp : 0 ∉ p.1 := fun hmem => Nat.lt_irrefl 0 (p.2.2 0 hmem)
      have hq : 0 ∉ q.1 := fun hmem => Nat.lt_irrefl 0 (q.2.2 0 hmem)
      rw [Multiset.count_eq_zero_of_notMem hp, Multiset.count_eq_zero_of_notMem hq]
    · let i : Fin (Nat.sqrt m) := ⟨a - 1, by omega⟩
      have he := congrArg (fun x => (x.1 i).val) h
      change p.1.count (a - 1 + 1) = q.1.count (a - 1 + 1) at he
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)] at he

/-- Encode conjugacy classes by multiplicities of short cycles and a padded list of long cycles. -/
private theorem conjugacyProfile_le (m : ℕ) : Nat.card (ConjClasses (Perm m)) ≤ profileBound m := by
  classical
  let r : ConjClasses (Perm m) → Perm m := fun C => (C.exists_rep).choose
  have hr (C : ConjClasses (Perm m)) : ConjClasses.mk (r C) = C := (C.exists_rep).choose_spec
  let prof : ConjClasses (Perm m) → CycleProfile m := fun C =>
    ⟨(r C).cycleType, by
      refine ⟨?_, fun a ha => (Equiv.Perm.one_lt_of_mem_cycleType ha).trans' Nat.zero_lt_one⟩
      simpa only [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le (r C)⟩
  have hinj : Function.Injective prof := by
    intro C D h
    have he : (r C).cycleType = (r D).cycleType := congrArg Subtype.val h
    have h' := Equiv.Perm.isConj_of_cycleType_eq he
    simpa only [hr] using ConjClasses.mk_eq_mk_iff_isConj.mpr h'
  calc
    Nat.card (ConjClasses (Perm m)) ≤
        Nat.card ((Fin (Nat.sqrt m) → Fin (m + 1)) ×
          (Fin (Nat.sqrt m) → Fin (m + 1))) :=
      Nat.card_le_card_of_injective (profileEncode ∘ prof) ((profileEncode_injective m).comp hinj)
    _ = profileBound m := by
      simp only [Nat.card_prod, Nat.card_pi, Nat.card_fin, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, profileBound, two_mul, pow_add]

/-- Encode a permutation by the images of its moved points after normalizing by the center.
The image list recovers the moved set, hence also its chosen enumeration. -/
private theorem permBall_le {m : ℕ} (r : Perm m) (t : ℕ) :
    Nat.card {q : Perm m // Nat.card {s : Fin m // q s ≠ r s} ≤ t} ≤ (1 + m)^t := by
  classical
  let B := {q : Perm m // Nat.card {s : Fin m // q s ≠ r s} ≤ t}
  let S (q : B) := {s : Fin m // q.val s ≠ r s}
  let e (q : B) : Fin (Nat.card (S q)) ≃ S q := (Finite.equivFin (S q)).symm
  let w (q : B) (i : Fin t) : Option (Fin m) :=
    if h : i.val < Nat.card (S q) then
      some (r.symm (q.val (e q ⟨i.val, h⟩).val))
    else none
  have mem (q : B) (s : Fin m) : (∃ i, w q i = some s) ↔ q.val s ≠ r s := by
    constructor
    · rintro ⟨i, hi⟩
      unfold w at hi
      split at hi
      next h =>
        have hs : r.symm (q.val (e q ⟨i.val, h⟩).val) = s :=
          Option.some.inj hi
        intro hfix
        have he : (e q ⟨i.val, h⟩).val = s := q.val.injective (by
          rw [hfix, ← hs, Equiv.apply_symm_apply])
        exact (e q ⟨i.val, h⟩).property (by rw [he, hfix])
      next _ => contradiction
    · intro hs
      let a := q.val.symm (r s)
      have ha : q.val a ≠ r a := by
        intro h
        have h' : r s = r a := by simpa only [a, Equiv.apply_symm_apply] using h
        have hsa := r.injective h'
        exact hs (by rw [hsa]; exact h)
      let j := (e q).symm ⟨a, ha⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt q.property⟩, ?_⟩
      have hj : j.val < Nat.card (S q) := j.isLt
      dsimp only [w]
      rw [dif_pos hj]
      change some (r.symm (q.val (e q j).val)) = some s
      simp only [j, Equiv.apply_symm_apply, a, Equiv.symm_apply_apply]
  have enum_eq (P P' : Fin m → Prop) (hP : P = P') (i : ℕ)
      (h₁ : i < Nat.card {s // P s}) (h₂ : i < Nat.card {s // P' s}) :
      ((Finite.equivFin {s // P s}).symm ⟨i, h₁⟩).val =
        ((Finite.equivFin {s // P' s}).symm ⟨i, h₂⟩).val := by
    subst P'
    rfl
  have winj : Function.Injective w := by
    intro q q' h
    have hS : ∀ s, q.val s ≠ r s ↔ q'.val s ≠ r s := by
      intro s
      rw [← mem q, ← mem q', h]
    have hpred : (fun s => q.val s ≠ r s) = (fun s => q'.val s ≠ r s) :=
      funext (fun s => propext (hS s))
    have htype : S q = S q' := congrArg (fun P : Fin m → Prop => {s // P s}) hpred
    apply Subtype.ext
    apply Equiv.ext
    intro s
    by_cases hs : q.val s ≠ r s
    · let j := (e q).symm ⟨s, hs⟩
      have hc : Nat.card (S q) = Nat.card (S q') := congrArg Nat.card htype
      have hj' : j.val < Nat.card (S q') := hc ▸ j.isLt
      have he : (e q ⟨j.val, j.isLt⟩).val = (e q' ⟨j.val, hj'⟩).val := by
        exact enum_eq _ _ hpred j.val j.isLt hj'
      have hw := congrFun h ⟨j.val, lt_of_lt_of_le j.isLt q.property⟩
      dsimp only [w] at hw
      rw [dif_pos j.isLt, dif_pos hj', ← he] at hw
      have hs' : (e q ⟨j.val, j.isLt⟩).val = s := by
        change (e q j).val = s
        simp only [j, Equiv.apply_symm_apply]
      rw [hs'] at hw
      exact r.symm.injective (Option.some.inj hw)
    · have hs' : ¬ q'.val s ≠ r s := fun hh => hs ((hS s).mpr hh)
      exact (not_ne_iff.mp hs).trans (not_ne_iff.mp hs').symm
  calc
    Nat.card B ≤ Nat.card (Fin t → Option (Fin m)) := Nat.card_le_card_of_injective w winj
    _ = (1 + m)^t := by simp [Nat.card_eq_fintype_card, Nat.add_comm]

/-- Reindexing by the second permutation turns commutation errors into errors of its conjugate. -/
private theorem conjugateErrorCard {m : ℕ} (r u : Perm m) :
    Nat.card {x : Fin m // (u * r * u⁻¹) x ≠ r x} = disagreements r u := by
  symm
  apply Nat.card_congr
  exact u.subtypeEquiv fun x => by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Two conjugators with the same image differ by an element commuting with the source. -/
private theorem commute_quotient_of_conjugate_eq {G : Type*} [Group G] (r u v : G)
    (h : v * r * v⁻¹ = u * r * u⁻¹) : Commute r (v⁻¹ * u) := by
  change r * (v⁻¹ * u) = v⁻¹ * u * r
  calc
    _ = v⁻¹ * (v * r * v⁻¹) * u := by group
    _ = v⁻¹ * (u * r * u⁻¹) * u := by rw [h]
    _ = _ := by group

/-- For each possible nearby conjugate, translation by a chosen conjugator injects its
fibre into the centralizer. -/
private theorem conjugatorCount_le {m : ℕ} (r : Perm m) (t : ℕ) :
    Nat.card {u : Perm m // disagreements r u ≤ t} ≤
    Nat.card {q : Perm m // Nat.card {x : Fin m // q x ≠ r x} ≤ t} *
      Nat.card {v : Perm m // Commute r v} := by
  let imageOf (u : Perm m) := u * r * u⁻¹
  let rep := Function.invFun imageOf
  let encode (u : {u : Perm m // disagreements r u ≤ t}) :
      {q : Perm m // Nat.card {x : Fin m // q x ≠ r x} ≤ t} ×
        {v : Perm m // Commute r v} :=
    (⟨imageOf u.val, (conjugateErrorCard r u.val).trans_le u.property⟩,
      ⟨(rep (imageOf u.val))⁻¹ * u.val,
        commute_quotient_of_conjugate_eq r _ _ (Function.invFun_eq (f := imageOf) ⟨u.val, rfl⟩)⟩)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective encode
  intro a b hab
  have hi : imageOf a.val = imageOf b.val := congrArg (fun z => z.1.val) hab
  have hj : (rep (imageOf a.val))⁻¹ * a.val = (rep (imageOf b.val))⁻¹ * b.val :=
    congrArg (fun z => z.2.val) hab
  rw [hi] at hj
  exact Subtype.ext (mul_left_cancel hj)

/-- The number of ordered permutation pairs with at most `t` commutation errors is bounded
by the permutation count, the cycle-profile bound, and the size bound for a Hamming ball. -/
theorem almostCommutingPairs_le (m t : ℕ) (hm : 1 ≤ m) :
    Nat.card {p : Perm m × Perm m // disagreements p.1 p.2 ≤ t} ≤
      m.factorial * profileBound m * (1 + m) ^ t := by
  classical
  lift m to ℕ+ using hm
  have hsum : (∑ r : Perm m, Nat.card {v : Perm m // Commute r v}) =
      Nat.card (ConjClasses (Perm m)) * Nat.card (Perm m) := by
    rw [← card_comm_eq_card_conjClasses_mul_card, ← Nat.card_sigma]
    exact Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype Commute).symm
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun r u : Perm m => disagreements r u ≤ t)),
    Nat.card_sigma]
  calc
    _ ≤ ∑ r : Perm m, (1 + m)^t * Nat.card {v : Perm m // Commute r v} := by
      exact Finset.sum_le_sum fun r _ =>
        (conjugatorCount_le r t).trans (Nat.mul_le_mul_right _ (permBall_le r t))
    _ = (1 + m)^t * (Nat.card (ConjClasses (Perm m)) * Nat.factorial m) := by
      rw [← Finset.mul_sum, hsum]
      simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (1 + m)^t * (profileBound m * Nat.factorial m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (conjugacyProfile_le m))
    _ = _ := by ac_rfl

end
end OpenProblems.QEDE018.WindowCount

open OpenProblems.QEDE018 OpenProblems.QEDE018.WindowCount in
theorem solution (m t : ℕ) (hm : 1 ≤ m) :
    Nat.card {p : Perm m × Perm m // disagreements p.1 p.2 ≤ t} ≤
      m.factorial * profileBound m * (1 + m) ^ t :=
  almostCommutingPairs_le m t hm
