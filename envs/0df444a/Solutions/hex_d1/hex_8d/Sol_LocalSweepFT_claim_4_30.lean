-- Prove2me | solution 1 for LocalSweepFT.claim_4_30
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:49:02.522806+00:00
-- url     : https://prove2.me/submissions/0ed420aa-f79c-4672-9808-224200a55c8c

import Mathlib
import Definitions.hex_b2.hex_e9.Def_LocalSweepFT_Chain
import Definitions.hex_28.hex_0f.Def_LocalSweepFT_xLog
import Definitions.hex_29.hex_be.Def_LocalSweepFT_liftOn
import Definitions.hex_70.hex_00.Def_LocalSweepFT_encMat

set_option autoImplicit false

namespace LS430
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


section claim
variable {n : ℕ} [NeZero n]

lemma inner_sum_left {i : ℕ} {ι : Type} (s : Finset ι) (f : ι → Chain (ZMod n) d i)
    (y : Chain (ZMod n) d i) :
    LocalSweepFT.inner (∑ k ∈ s, f k) y = ∑ k ∈ s, LocalSweepFT.inner (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LocalSweepFT.inner]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, inner_add_left, ih]

lemma inner_fin {i : ℕ} (x y : Chain (ZMod n) d i) :
    LocalSweepFT.inner x y = ∑ c, x c * y c := by
  unfold LocalSweepFT.inner
  exact Finsupp.sum_fintype _ _ (fun _ => zero_mul _)

lemma inner_comm {i : ℕ} (x y : Chain (ZMod n) d i) :
    LocalSweepFT.inner x y = LocalSweepFT.inner y x := by
  rw [inner_fin, inner_fin]; exact sum_congr rfl fun c _ => mul_comm _ _

lemma unitVec_apply (g j : Fin d) : (unitVec g : Vtx (ZMod n) d) j = if j = g then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

lemma bdry_xLog {i : ℕ} (S : DirSet d i) : bdry (xLog (n := n) S) = 0 := by
  set U := (univ : Finset (Vtx (ZMod n) d)).filter (fun u => ∀ j, j ∉ S.1 → u j = 0)
  unfold xLog
  rw [map_sum]
  simp only [bdry_single]
  unfold bdryCell
  show ∑ u ∈ U, ∑ g : {g // g ∈ S.1}, (Finsupp.single (u, S.erase g.1 g.2) (1 : ZMod 2) +
    Finsupp.single (u + unitVec g.1, S.erase g.1 g.2) 1) = 0
  rw [sum_comm]
  refine sum_eq_zero fun g _ => ?_
  rw [sum_add_distrib]
  have : ∑ u ∈ U, Finsupp.single (u + unitVec g.1, S.erase g.1 g.2) (1 : ZMod 2) =
      ∑ u ∈ U, Finsupp.single (u, S.erase g.1 g.2) (1 : ZMod 2) := by
    refine sum_nbij' (fun u => u + unitVec g.1) (fun u => u - unitVec g.1) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [U, mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
      intro j hj
      have : j ≠ g.1 := fun h => hj (h ▸ g.2)
      simp [unitVec_apply, this, hu j hj]
    · intro u hu
      simp only [U, mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
      intro j hj
      have : j ≠ g.1 := fun h => hj (h ▸ g.2)
      simp [unitVec_apply, this, hu j hj]
    · intro u _; simp
    · intro u _; simp
    · intro u _; rfl
  rw [this]; exact two_eq _

lemma cobdry_zLog {i : ℕ} (S : DirSet d i) : cobdry (zLog (n := n) S) = 0 := by
  set U := (univ : Finset (Vtx (ZMod n) d)).filter (fun u => ∀ j, j ∈ S.1 → u j = 0)
  unfold zLog
  rw [map_sum]
  simp only [cobdry_single]
  unfold cobdryCell
  show ∑ u ∈ U, ∑ g : {g // g ∉ S.1}, (Finsupp.single (u, S.insert g.1 g.2) (1 : ZMod 2) +
    Finsupp.single (u - unitVec g.1, S.insert g.1 g.2) 1) = 0
  rw [sum_comm]
  refine sum_eq_zero fun g _ => ?_
  rw [sum_add_distrib]
  have : ∑ u ∈ U, Finsupp.single (u - unitVec g.1, S.insert g.1 g.2) (1 : ZMod 2) =
      ∑ u ∈ U, Finsupp.single (u, S.insert g.1 g.2) (1 : ZMod 2) := by
    refine sum_nbij' (fun u => u - unitVec g.1) (fun u => u + unitVec g.1) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [U, mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
      intro j hj
      have : j ≠ g.1 := fun h => g.2 (h ▸ hj)
      simp [unitVec_apply, this, hu j hj]
    · intro u hu
      simp only [U, mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
      intro j hj
      have : j ≠ g.1 := fun h => g.2 (h ▸ hj)
      simp [unitVec_apply, this, hu j hj]
    · intro u _; simp
    · intro u _; simp
    · intro u _; rfl
  rw [this]; exact two_eq _

lemma inner_xz {i : ℕ} (S : DirSet d i) :
    LocalSweepFT.inner (xLog (n := n) S) (zLog S) = 1 := by
  unfold xLog
  rw [inner_sum_left, Finset.sum_congr rfl fun k _ => inner_single_left _ _ _]
  simp only [one_mul]
  unfold zLog
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, and_true]
  simp only [sum_ite_eq', mem_filter, mem_univ, true_and]
  rw [sum_boole]
  have : (univ.filter fun u : Vtx (ZMod n) d => ∀ j, j ∉ S.1 → u j = 0).filter
      (fun u => ∀ j, j ∈ S.1 → u j = 0) = {0} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; funext j; by_cases hj : j ∈ S.1
      · exact h2 j hj
      · exact h1 j hj
    · rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [this]; simp

end claim

theorem main (d d' n : ℕ) [NeZero n] (h1 : 1 ≤ d') (h2 : d' < d) (S : DirSet d d') :
    bdry (xLog (n := n) S) = 0 ∧
    cobdry (zLog (n := n) S) = 0 ∧
    LocalSweepFT.inner (xLog (n := n) S) (zLog S) = 1 ∧
    xLog (n := n) S ∉ bdryRange (ZMod n) d d' ∧
    (∀ y : Chain (ZMod n) d (d' - 1), Chain.recast (by omega) (cobdry y) ≠ zLog (n := n) S) ∧
    xOn ⇑(xLog (n := n) S) * zOn ⇑(zLog (n := n) S) =
      -(zOn ⇑(zLog (n := n) S) * xOn ⇑(xLog (n := n) S)) := by
  have hxz := inner_xz (n := n) S
  refine ⟨bdry_xLog S, cobdry_zLog S, hxz, ?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have h0 : LocalSweepFT.inner (xLog (n := n) S) (zLog S) = 0 := by
      rw [← hy, inner_comm, ← adj, cobdry_zLog]; simp [LocalSweepFT.inner]
    rw [hxz] at h0; exact one_ne_zero h0
  · obtain ⟨k, rfl⟩ : ∃ k, d' = k + 1 := ⟨d' - 1, by omega⟩
    intro y hy
    have hid : Chain.recast (R := ZMod n) (d := d) (show k + 1 - 1 + 1 = k + 1 by omega) (cobdry y) =
        cobdry y := by
      unfold Chain.recast
      have : Cell.recast (R := ZMod n) (d := d) (show k + 1 - 1 + 1 = k + 1 by omega) = id := by
        funext c; rfl
      rw [this, Finsupp.mapDomain_id]
    rw [hid] at hy
    have h0 : LocalSweepFT.inner (xLog (n := n) S) (zLog S) = 0 := by
      rw [← hy, inner_comm, adj, bdry_xLog]
      simp [LocalSweepFT.inner]
    rw [hxz] at h0; exact one_ne_zero h0
  · have hsum : ∑ q, (zLog (n := n) S) q * (xLog (n := n) S) q = 1 := by
      rw [← inner_fin, inner_comm, hxz]
    ext a b
    simp only [Matrix.mul_apply, Matrix.neg_apply, xOn, zOn]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · simp only [if_true]
      by_cases hab : a = b + ⇑(xLog (n := n) S)
      · rw [if_pos hab, hab]
        have e : ∑ q, (zLog (n := n) S) q * (b + ⇑(xLog (n := n) S)) q =
            ∑ q, (zLog (n := n) S) q * b q + 1 := by
          rw [← hsum, ← sum_add_distrib]
          refine sum_congr rfl fun q _ => ?_
          simp [mul_add]
        rw [e, one_mul, mul_one]
        generalize (∑ q, (zLog (n := n) S) q * b q) = t
        have h01 : t = 0 ∨ t = 1 := by revert t; decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rcases h01 with rfl | rfl
        · simp [sgn]
        · simp [sgn, h11]
      · simp [hab]
    · intro m _ hm; simp [Ne.symm hm]
    · simp
    · intro m _ hm; simp [hm]
    · simp

end LS430

theorem solution (d d' n : ℕ) [NeZero n] (h1 : 1 ≤ d') (h2 : d' < d) (S : LocalSweepFT.DirSet d d') :
    LocalSweepFT.bdry (LocalSweepFT.xLog (n := n) S) = 0 ∧
    LocalSweepFT.cobdry (LocalSweepFT.zLog (n := n) S) = 0 ∧
    LocalSweepFT.inner (LocalSweepFT.xLog (n := n) S) (LocalSweepFT.zLog S) = 1 ∧
    LocalSweepFT.xLog (n := n) S ∉ LocalSweepFT.bdryRange (ZMod n) d d' ∧
    (∀ y : LocalSweepFT.Chain (ZMod n) d (d' - 1),
      LocalSweepFT.Chain.recast (by omega) (LocalSweepFT.cobdry y) ≠ LocalSweepFT.zLog (n := n) S) ∧
    LocalSweepFT.xOn ⇑(LocalSweepFT.xLog (n := n) S) * LocalSweepFT.zOn ⇑(LocalSweepFT.zLog (n := n) S) =
      -(LocalSweepFT.zOn ⇑(LocalSweepFT.zLog (n := n) S) * LocalSweepFT.xOn ⇑(LocalSweepFT.xLog (n := n) S)) :=
  LS430.main d d' n h1 h2 S

#print axioms solution
