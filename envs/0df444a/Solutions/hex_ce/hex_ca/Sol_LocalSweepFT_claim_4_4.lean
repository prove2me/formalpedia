-- Prove2me | solution 1 for LocalSweepFT.claim_4_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:45:13.729494+00:00
-- url     : https://prove2.me/submissions/9de77384-48e2-4740-9bb4-21d74a20a0c9

import Mathlib
import Definitions.hex_b2.hex_e9.Def_LocalSweepFT_Chain

set_option autoImplicit false

namespace LS44
open LocalSweepFT Finset

variable {R : Type} [CommRing R] [DecidableEq R] {d : ℕ}

lemma two_eq {X : Type} (z : X →₀ ZMod 2) : z + z = 0 := by
  ext c
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  generalize z c = t
  revert t; decide

lemma bdry_single {i : ℕ} (c : Cell R d i) : bdry (Finsupp.single c (1 : ZMod 2)) = bdryCell c := by
  simp [bdry]

lemma cobdry_single {i : ℕ} (c : Cell R d i) :
    cobdry (Finsupp.single c (1 : ZMod 2)) = cobdryCell c := by
  simp [cobdry]

lemma bb_cell {i : ℕ} (c : Cell R d i) : bdry (bdryCell c) = 0 := by
  obtain ⟨v, S⟩ := c
  let Ix := Σ g : {g // g ∈ S.1}, {h // h ∈ S.1.erase g.1}
  let EE : Ix → DirSet d (i - 1 - 1) := fun x => (S.erase x.1.1 x.1.2).erase x.2.1 x.2.2
  let Q : Ix → Chain R d (i - 1 - 1) := fun x =>
    Finsupp.single (v, EE x) 1 + Finsupp.single (v + unitVec x.2.1, EE x) 1 +
      (Finsupp.single (v + unitVec x.1.1, EE x) 1 +
        Finsupp.single (v + unitVec x.1.1 + unitVec x.2.1, EE x) 1)
  have hsum : bdry (bdryCell (v, S)) = ∑ x : Ix, Q x := by
    unfold bdryCell
    rw [map_sum, Fintype.sum_sigma]
    refine sum_congr rfl fun g _ => ?_
    rw [map_add, bdry_single, bdry_single]
    unfold bdryCell
    rw [← sum_add_distrib]
    rfl
  rw [hsum]
  have hne : ∀ x : Ix, x.1.1 ≠ x.2.1 := fun x => (Finset.ne_of_mem_erase x.2.2).symm
  let σ : Ix → Ix := fun x =>
    ⟨⟨x.2.1, (Finset.mem_erase.1 x.2.2).2⟩, ⟨x.1.1, Finset.mem_erase.2 ⟨hne x, x.1.2⟩⟩⟩
  have hEE : ∀ x, EE (σ x) = EE x := by
    intro x
    apply Subtype.ext
    exact Finset.erase_right_comm
  have hQ : ∀ x, Q (σ x) = Q x := by
    intro x
    simp only [Q, hEE]
    have : v + unitVec (σ x).1.1 + unitVec (σ x).2.1 = v + unitVec x.1.1 + unitVec x.2.1 :=
      add_right_comm _ _ _
    rw [this]
    abel
  refine Finset.sum_ninvolution σ (fun x => by rw [hQ]; exact two_eq _)
    (fun x _ h => hne x (congrArg (fun y : Ix => y.1.1) h).symm) (fun x => mem_univ _)
    (fun x => rfl)

theorem bb {i : ℕ} (x : Chain R d i) : bdry (bdry x) = 0 := by
  have : (bdry (R := R) (d := d) (i := i - 1)).comp (bdry (R := R) (d := d) (i := i)) = 0 := by
    refine Finsupp.lhom_ext fun c a => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply,
      show Finsupp.single c a = a • Finsupp.single c (1 : ZMod 2) by simp,
      map_smul, map_smul, bdry_single, bb_cell, smul_zero]
  exact LinearMap.congr_fun this x


lemma cc_cell {i : ℕ} (c : Cell R d i) : cobdry (cobdryCell c) = 0 := by
  obtain ⟨v, S⟩ := c
  let Ix := Σ g : {g // g ∉ S.1}, {h // h ∉ insert g.1 S.1}
  let EE : Ix → DirSet d (i + 1 + 1) := fun x => (S.insert x.1.1 x.1.2).insert x.2.1 x.2.2
  let Q : Ix → Chain R d (i + 1 + 1) := fun x =>
    Finsupp.single (v, EE x) 1 + Finsupp.single (v - unitVec x.2.1, EE x) 1 +
      (Finsupp.single (v - unitVec x.1.1, EE x) 1 +
        Finsupp.single (v - unitVec x.1.1 - unitVec x.2.1, EE x) 1)
  have hsum : cobdry (cobdryCell (v, S)) = ∑ x : Ix, Q x := by
    unfold cobdryCell
    rw [map_sum, Fintype.sum_sigma]
    refine sum_congr rfl fun g _ => ?_
    rw [map_add, cobdry_single, cobdry_single]
    unfold cobdryCell
    rw [← sum_add_distrib]
    rfl
  rw [hsum]
  have hne : ∀ x : Ix, x.1.1 ≠ x.2.1 := fun x h => x.2.2 (h ▸ Finset.mem_insert_self _ _)
  have hnS : ∀ x : Ix, x.2.1 ∉ S.1 := fun x h => x.2.2 (Finset.mem_insert_of_mem h)
  let σ : Ix → Ix := fun x =>
    ⟨⟨x.2.1, hnS x⟩, ⟨x.1.1, by
      rw [Finset.mem_insert, not_or]; exact ⟨hne x, x.1.2⟩⟩⟩
  have hEE : ∀ x, EE (σ x) = EE x := by
    intro x
    apply Subtype.ext
    exact Finset.insert_comm _ _ _
  have hQ : ∀ x, Q (σ x) = Q x := by
    intro x
    simp only [Q, hEE]
    have : v - unitVec (σ x).1.1 - unitVec (σ x).2.1 = v - unitVec x.1.1 - unitVec x.2.1 :=
      sub_right_comm _ _ _
    rw [this]
    abel
  refine Finset.sum_ninvolution σ (fun x => by rw [hQ]; exact two_eq _)
    (fun x _ h => hne x (congrArg (fun y : Ix => y.1.1) h).symm) (fun x => mem_univ _)
    (fun x => rfl)

theorem cc {i : ℕ} (x : Chain R d i) : cobdry (cobdry x) = 0 := by
  have : (cobdry (R := R) (d := d) (i := i + 1)).comp (cobdry (R := R) (d := d) (i := i)) = 0 := by
    refine Finsupp.lhom_ext fun c a => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply,
      show Finsupp.single c a = a • Finsupp.single c (1 : ZMod 2) by simp,
      map_smul, map_smul, cobdry_single, cc_cell, smul_zero]
  exact LinearMap.congr_fun this x

lemma key_iff (S T : Finset (Fin d)) (g : Fin d) :
    (g ∉ S ∧ insert g S = T) ↔ (g ∈ T ∧ T.erase g = S) := by
  constructor
  · rintro ⟨hg, rfl⟩
    exact ⟨Finset.mem_insert_self _ _, Finset.erase_insert hg⟩
  · rintro ⟨hg, rfl⟩
    exact ⟨Finset.notMem_erase _ _, Finset.insert_erase hg⟩

lemma coeff {i : ℕ} (c : Cell R d i) (f : Cell R d (i + 1)) :
    cobdryCell c f = (bdryCell f : Chain R d i) c := by
  obtain ⟨v, S⟩ := c
  obtain ⟨w, T⟩ := f
  unfold cobdryCell bdryCell
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, DirSet.insert, DirSet.erase,
    Subtype.ext_iff]
  rw [← Finset.sum_subtype (univ.filter fun g => g ∉ S.1) (by simp)
      (fun g => (if v = w ∧ insert g S.1 = T.1 then (1 : ZMod 2) else 0) +
        if v - unitVec g = w ∧ insert g S.1 = T.1 then 1 else 0),
    ← Finset.sum_subtype (univ.filter fun g => g ∈ T.1) (by simp)
      (fun g => (if w = v ∧ T.1.erase g = S.1 then (1 : ZMod 2) else 0) +
        if w + unitVec g = v ∧ T.1.erase g = S.1 then 1 else 0),
    sum_filter, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases hk : g ∉ S.1 ∧ insert g S.1 = T.1
  · have hk' := (key_iff _ _ _).1 hk
    rw [if_pos hk.1, if_pos hk'.1]
    have e1 : (v = w ∧ insert g S.1 = T.1) ↔ (w = v ∧ T.1.erase g = S.1) :=
      ⟨fun h => ⟨h.1.symm, hk'.2⟩, fun h => ⟨h.1.symm, hk.2⟩⟩
    have e2 : (v - unitVec g = w ∧ insert g S.1 = T.1) ↔ (w + unitVec g = v ∧ T.1.erase g = S.1) :=
      ⟨fun h => ⟨by rw [← h.1]; abel, hk'.2⟩, fun h => ⟨by rw [← h.1]; abel, hk.2⟩⟩
    simp only [e1, e2]
  · have hk' : ¬ (g ∈ T.1 ∧ T.1.erase g = S.1) := fun h => hk ((key_iff _ _ _).2 h)
    have l0 : (if g ∉ S.1 then (if v = w ∧ insert g S.1 = T.1 then (1 : ZMod 2) else 0) +
        (if v - unitVec g = w ∧ insert g S.1 = T.1 then 1 else 0) else 0) = 0 := by
      by_cases hg : g ∉ S.1
      · have : insert g S.1 ≠ T.1 := fun h => hk ⟨hg, h⟩
        simp [hg, this]
      · simp [hg]
    have r0 : (if g ∈ T.1 then (if w = v ∧ T.1.erase g = S.1 then (1 : ZMod 2) else 0) +
        (if w + unitVec g = v ∧ T.1.erase g = S.1 then 1 else 0) else 0) = 0 := by
      by_cases hg : g ∈ T.1
      · have : T.1.erase g ≠ S.1 := fun h => hk' ⟨hg, h⟩
        simp [hg, this]
      · simp [hg]
    rw [l0, r0]

lemma inner_add_left {i : ℕ} (a b y : Chain R d i) : LocalSweepFT.inner (a + b) y = LocalSweepFT.inner a y + LocalSweepFT.inner b y := by
  unfold LocalSweepFT.inner
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma inner_add_right {i : ℕ} (z a b : Chain R d i) : LocalSweepFT.inner z (a + b) = LocalSweepFT.inner z a + LocalSweepFT.inner z b := by
  unfold LocalSweepFT.inner
  simp only [Finsupp.add_apply, mul_add]
  exact Finsupp.sum_add

lemma inner_single_left {i : ℕ} (c : Cell R d i) (a : ZMod 2) (y : Chain R d i) :
    LocalSweepFT.inner (Finsupp.single c a) y = a * y c := by
  unfold LocalSweepFT.inner
  exact Finsupp.sum_single_index (zero_mul _)

lemma inner_smul_left {i : ℕ} (a : ZMod 2) (z y : Chain R d i) :
    LocalSweepFT.inner (a • z) y = a * LocalSweepFT.inner z y := by
  unfold LocalSweepFT.inner
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

lemma inner_single_right {i : ℕ} (z : Chain R d i) (f : Cell R d i) (b : ZMod 2) :
    LocalSweepFT.inner z (Finsupp.single f b) = z f * b := by
  unfold LocalSweepFT.inner
  rw [Finsupp.sum, Finset.sum_eq_single f]
  · simp
  · intro c _ hc; simp [Finsupp.single_apply, Ne.symm hc]
  · intro hf; rw [Finsupp.notMem_support_iff.1 hf, zero_mul]

lemma adj_cell {i : ℕ} (c : Cell R d i) (y : Chain R d (i + 1)) :
    LocalSweepFT.inner (cobdryCell c) y = (bdry y : Chain R d i) c := by
  induction y using Finsupp.induction_linear with
  | zero => simp [LocalSweepFT.inner]
  | add a b ha hb => rw [inner_add_right, ha, hb, map_add, Finsupp.add_apply]
  | single f b =>
    rw [inner_single_right, show Finsupp.single f b = b • Finsupp.single f (1 : ZMod 2) by simp,
      map_smul, bdry_single, Finsupp.smul_apply, smul_eq_mul, coeff, mul_comm]

theorem adj {i : ℕ} (x : Chain R d i) (y : Chain R d (i + 1)) :
    LocalSweepFT.inner (cobdry x) y = LocalSweepFT.inner x (bdry y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [LocalSweepFT.inner]
  | add a b ha hb => rw [map_add, inner_add_left, inner_add_left, ha, hb]
  | single c a =>
    rw [show Finsupp.single c a = a • Finsupp.single c (1 : ZMod 2) by simp, map_smul,
      cobdry_single, inner_smul_left, adj_cell, inner_smul_left, inner_single_left, one_mul]

theorem main (R : Type) [CommRing R] [DecidableEq R] (d i : ℕ) :
    (∀ x : Chain R d i, bdry (bdry x) = 0) ∧
    (∀ x : Chain R d i, cobdry (cobdry x) = 0) ∧
    (∀ (x : Chain R d i) (y : Chain R d (i + 1)), inner (cobdry x) y = inner x (bdry y)) ∧
    bdryRange R d i ≤ LinearMap.ker (bdry (R := R) (d := d) (i := i)) := by
  refine ⟨bb, cc, adj, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact bb y

end LS44

theorem solution (R : Type) [CommRing R] [DecidableEq R] (d i : ℕ) :
    (∀ x : LocalSweepFT.Chain R d i, LocalSweepFT.bdry (LocalSweepFT.bdry x) = 0) ∧
    (∀ x : LocalSweepFT.Chain R d i, LocalSweepFT.cobdry (LocalSweepFT.cobdry x) = 0) ∧
    (∀ (x : LocalSweepFT.Chain R d i) (y : LocalSweepFT.Chain R d (i + 1)),
      LocalSweepFT.inner (LocalSweepFT.cobdry x) y = LocalSweepFT.inner x (LocalSweepFT.bdry y)) ∧
    LocalSweepFT.bdryRange R d i ≤
      LinearMap.ker (LocalSweepFT.bdry (R := R) (d := d) (i := i)) :=
  LS44.main R d i

#print axioms solution
