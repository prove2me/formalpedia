-- Prove2me | solution 1 for SeymourMFMC.Binary.exists_minCE
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:30:33.728134+00:00
-- url     : https://prove2.me/submissions/0e916358-d906-4425-9694-cac688f7472e

import Mathlib
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_4f.hex_72.Thm_SeymourMFMC_Binary_hasQ6Minor_of_rep

namespace SeymourMFMC.Binary

/-! ## General helpers -/

private lemma rz_tauW_eq {α : Type*} [DecidableEq α] {L1 L2 : Finset (Finset α)}
    {w1 w2 : α → ℕ}
    (hne : (blocker L1).Nonempty ↔ (blocker L2).Nonempty)
    (h12 : ∀ B ∈ blocker L1, ∃ B' ∈ blocker L2, ∑ x ∈ B', w2 x ≤ ∑ x ∈ B, w1 x)
    (h21 : ∀ B ∈ blocker L2, ∃ B' ∈ blocker L1, ∑ x ∈ B', w1 x ≤ ∑ x ∈ B, w2 x) :
    tauW L1 w1 = tauW L2 w2 := by
  by_cases h1 : (blocker L1).Nonempty
  · have h2 := hne.1 h1
    obtain ⟨B1, hB1, e1⟩ := exists_tauW w1 h1
    obtain ⟨B2, hB2, e2⟩ := exists_tauW w2 h2
    obtain ⟨B1', hB1', le1⟩ := h21 B2 hB2
    obtain ⟨B2', hB2', le2⟩ := h12 B1 hB1
    have := tauW_le w1 hB1'
    have := tauW_le w2 hB2'
    omega
  · have h2 : ¬ (blocker L2).Nonempty := fun h => h1 (hne.2 h)
    unfold tauW
    rw [dif_neg h1, dif_neg h2]

private lemma rz_npts_le {α : Type*} [DecidableEq α] {L L' : Finset (Finset α)} (π : α → α)
    (hπ : ∀ x ∈ ground L', π x ∈ ground L)
    (h : ∀ x ∈ ground L', ∀ y ∈ ground L', point L (π x) = point L (π y) →
      point L' x = point L' y) : npts L' ≤ npts L := by
  classical
  unfold npts
  have h1 : ((ground L').image (point L')).card ≤
      ((ground L').image (fun x => point L (π x))).card := by
    let f : Finset α → Finset α := fun P =>
      if hP : ∃ x ∈ ground L', point L (π x) = P then point L' hP.choose else ∅
    refine Finset.card_le_card_of_surjOn f ?_
    intro Q hQ
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hQ ⊢
    obtain ⟨x, hx, rfl⟩ := hQ
    refine ⟨point L (π x), ⟨x, hx, rfl⟩, ?_⟩
    have hP : ∃ y ∈ ground L', point L (π y) = point L (π x) := ⟨x, hx, rfl⟩
    simp only [f, dif_pos hP]
    exact h _ hP.choose_spec.1 _ hx hP.choose_spec.2
  have h2 : ((ground L').image (fun x => point L (π x))) ⊆ (ground L).image (point L) := by
    intro P hP
    rw [Finset.mem_image] at hP ⊢
    obtain ⟨x, hx, rfl⟩ := hP
    exact ⟨π x, hπ x hx, rfl⟩
  exact h1.trans (Finset.card_le_card h2)

variable {α : Type*} [DecidableEq α]

private lemma rz_load (L : Finset (Finset α)) (q : Finset α → ℕ) (y : α) :
    ∑ A ∈ L.filter (fun A => y ∈ A), q A = ∑ A ∈ L, if y ∈ A then q A else 0 :=
  Finset.sum_filter _ _

/-! ## Deletion of a single element -/

private lemma rz_mem_del {L : Finset (Finset α)} {u : α} {A : Finset α} :
    A ∈ deletion L {u} ↔ A ∈ L ∧ u ∉ A := by
  simp [deletion, Finset.disjoint_singleton_right]

private lemma rz_del_sub (L : Finset (Finset α)) (u : α) : deletion L {u} ⊆ L :=
  Finset.filter_subset _ _

private lemma rz_ground_del_sub (L : Finset (Finset α)) (u : α) :
    ground (deletion L {u}) ⊆ ground L := by
  intro y hy
  obtain ⟨A, hA, hyA⟩ := mem_ground.1 hy
  exact mem_ground.2 ⟨A, rz_del_sub L u hA, hyA⟩

private lemma rz_not_mem_ground_del (L : Finset (Finset α)) (u : α) :
    u ∉ ground (deletion L {u}) := by
  intro hu
  obtain ⟨A, hA, huA⟩ := mem_ground.1 hu
  exact (rz_mem_del.1 hA).2 huA

private lemma rz_del_clutter {L : Finset (Finset α)} (hL : IsClutter L) (u : α) :
    IsClutter (deletion L {u}) := fun A hA B hB h =>
  hL A (rz_del_sub L u hA) B (rz_del_sub L u hB) h

private lemma rz_del_ne {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅}) (u : α) :
    deletion L {u} ≠ {∅} := by
  intro h
  have : (∅ : Finset α) ∈ deletion L {u} := by rw [h]; exact Finset.mem_singleton_self _
  exact empty_not_mem_of_ne hL hne (rz_del_sub L u this)

private lemma rz_del_meets {L : Finset (Finset α)} {u : α} {B : Finset α}
    (hB : B ∈ blocker L) : Meets (deletion L {u}) (B.erase u) := by
  intro A hA
  obtain ⟨y, hy⟩ := blocker_meets hB (rz_del_sub L u hA)
  rw [Finset.mem_inter] at hy
  refine ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_erase.2 ⟨?_, hy.2⟩⟩⟩
  rintro rfl
  exact (rz_mem_del.1 hA).2 hy.1

private lemma rz_del_blocker_of {L : Finset (Finset α)} {u : α} {B : Finset α}
    (hB : B ∈ blocker L) : ∃ B' ∈ blocker (deletion L {u}), B' ⊆ B.erase u :=
  exists_blocker_subset _ _ (rz_del_meets hB)

private lemma rz_blocker_del {L : Finset (Finset α)} {u : α} {B' : Finset α}
    (hB' : B' ∈ blocker (deletion L {u})) : ∃ B ∈ blocker L, B' = B.erase u := by
  obtain ⟨hB'G, hB'M, hB'min⟩ := mem_blocker.1 hB'
  have hM : Meets L (insert u B') := by
    intro A hA
    by_cases huA : u ∈ A
    · exact ⟨u, Finset.mem_inter.2 ⟨huA, Finset.mem_insert_self _ _⟩⟩
    · obtain ⟨y, hy⟩ := hB'M A (rz_mem_del.2 ⟨hA, huA⟩)
      rw [Finset.mem_inter] at hy
      exact ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_insert_of_mem hy.2⟩⟩
  obtain ⟨B, hB, hBsub⟩ := exists_blocker_subset L _ hM
  refine ⟨B, hB, ?_⟩
  have h1 : B.erase u ⊆ B' := by
    intro y hy
    rw [Finset.mem_erase] at hy
    rcases Finset.mem_insert.1 (hBsub hy.2) with h | h
    · exact absurd h hy.1
    · exact h
  obtain ⟨B'', hB'', hB''sub⟩ := rz_del_blocker_of (u := u) hB
  have h2 : B'' ⊆ B' := hB''sub.trans h1
  have h3 : B'' = B' := by
    by_contra hne
    exact hB'min B'' (Finset.ssubset_iff_subset_ne.2 ⟨h2, hne⟩) (mem_blocker.1 hB'').2.1
  exact le_antisymm (h3 ▸ hB''sub) h1

private lemma rz_del_binary {L : Finset (Finset α)} (hbin : IsBinary L) (u : α) :
    IsBinary (deletion L {u}) := by
  intro A hA B' hB'
  obtain ⟨B, hB, rfl⟩ := rz_blocker_del hB'
  have huA := (rz_mem_del.1 hA).2
  rw [Finset.inter_erase, Finset.erase_eq_of_notMem
    (fun h => huA (Finset.mem_inter.1 h).1)]
  exact hbin A (rz_del_sub L u hA) B hB

private lemma rz_del_bne {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅}) (u : α) :
    (blocker (deletion L {u})).Nonempty :=
  blocker_nonempty (rz_del_clutter hL u) (rz_del_ne hL hne u)

private lemma rz_del_tauW {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅})
    {u : α} {w : α → ℕ} (hw : w u = 0) : tauW (deletion L {u}) w = tauW L w := by
  refine rz_tauW_eq ⟨fun _ => blocker_nonempty hL hne, fun _ => rz_del_bne hL hne u⟩ ?_ ?_
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := rz_blocker_del hB'
    exact ⟨B, hB, (Finset.sum_erase B hw).ge⟩
  · intro B hB
    obtain ⟨B', hB', hsub⟩ := rz_del_blocker_of (u := u) hB
    exact ⟨B', hB', (Finset.sum_le_sum_of_subset hsub).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))⟩

private lemma rz_sum_del (L : Finset (Finset α)) (u : α) (g : Finset α → ℕ) :
    ∑ A ∈ deletion L {u}, g A = ∑ A ∈ L, if u ∈ A then 0 else g A := by
  unfold deletion
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : u ∈ A <;> simp [h, Finset.disjoint_singleton_right]

private lemma rz_del_packsW {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅})
    {u : α} {w : α → ℕ} (hw : w u = 0) : PacksW (deletion L {u}) w ↔ PacksW L w := by
  rw [packsW_iff (rz_del_bne hL hne u), packsW_iff (blocker_nonempty hL hne),
    rz_del_tauW hL hne hw]
  constructor
  · rintro ⟨q, hq, hv⟩
    refine ⟨fun A => if u ∈ A then 0 else q A, ?_, ?_⟩
    · intro y hy
      rw [rz_load]
      by_cases hyD : y ∈ ground (deletion L {u})
      · have := hq y hyD
        rw [rz_load, rz_sum_del] at this
        refine le_trans (le_of_eq ?_) this
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases h1 : y ∈ A <;> by_cases h2 : u ∈ A <;> simp [h1, h2]
      · have : ∑ A ∈ L, (if y ∈ A then (fun A => if u ∈ A then 0 else q A) A else 0) = 0 := by
          refine Finset.sum_eq_zero fun A hA => ?_
          by_cases h1 : y ∈ A
          · by_cases h2 : u ∈ A
            · simp [h1, h2]
            · exact absurd (mem_ground.2 ⟨A, rz_mem_del.2 ⟨hA, h2⟩, h1⟩) hyD
          · simp [h1]
        rw [this]; exact Nat.zero_le _
    · rw [← hv, rz_sum_del]
  · rintro ⟨q, hq, hv⟩
    have hz : ∀ A ∈ L, u ∈ A → q A = 0 := by
      intro A hA huA
      have hu : u ∈ ground L := mem_ground.2 ⟨A, hA, huA⟩
      have h1 := hq u hu
      rw [hw] at h1
      have h2 : q A ≤ ∑ A ∈ L.filter (fun A => u ∈ A), q A :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨hA, huA⟩)
      omega
    refine ⟨q, ?_, ?_⟩
    · intro y hy
      refine le_trans ?_ (hq y (rz_ground_del_sub L u hy))
      exact Finset.sum_le_sum_of_subset
        (Finset.filter_subset_filter _ (rz_del_sub L u))
    · rw [← hv, rz_sum_del]
      refine Finset.sum_congr rfl fun A hA => ?_
      by_cases h : u ∈ A
      · simp [h, hz A hA h]
      · simp [h]

private lemma rz_del_critW_mem {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅})
    {u : α} {w : α → ℕ} (hw : w u = 0) (hc : CritW L w) :
    ∀ v ∈ ground L, 0 < w v → ∃ B' ∈ blocker (deletion L {u}), v ∈ B' ∧
      ∑ x ∈ B', w x = tauW (deletion L {u}) w := by
  intro v hv hwv
  obtain ⟨B, hB, hvB, hBw⟩ := hc v hv hwv
  obtain ⟨B', hB', hsub⟩ := rz_del_blocker_of (u := u) hB
  have hvu : v ≠ u := by rintro rfl; omega
  have e1 : ∑ x ∈ B.erase u, w x = ∑ x ∈ B, w x := Finset.sum_erase B hw
  have e2 := tauW_le w hB'
  rw [rz_del_tauW hL hne hw] at e2 ⊢
  have e3 : ∑ x ∈ B', w x ≤ ∑ x ∈ B.erase u, w x := Finset.sum_le_sum_of_subset hsub
  refine ⟨B', hB', ?_, by omega⟩
  by_contra hvB'
  have hsub2 : insert v B' ⊆ B.erase u := Finset.insert_subset (Finset.mem_erase.2 ⟨hvu, hvB⟩) hsub
  have := Finset.sum_le_sum_of_subset (f := w) hsub2
  rw [Finset.sum_insert hvB'] at this
  omega

private lemma rz_del_critW {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅})
    {u : α} {w : α → ℕ} (hw : w u = 0) (hc : CritW L w) : CritW (deletion L {u}) w :=
  fun v hv hwv => rz_del_critW_mem hL hne hw hc v (rz_ground_del_sub L u hv) hwv

private lemma rz_del_ground_supp {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅})
    {u : α} {w : α → ℕ} (hw : w u = 0) (hc : CritW L w) :
    ∀ v ∈ ground L, 0 < w v → v ∈ ground (deletion L {u}) := by
  intro v hv hwv
  obtain ⟨B', hB', hvB', -⟩ := rz_del_critW_mem hL hne hw hc v hv hwv
  exact blocker_subset_ground hB' hvB'

private lemma rz_del_point {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    {u x y : α} (hx : x ∈ ground (deletion L {u})) (hy : y ∈ ground (deletion L {u}))
    (h : y ∈ point L x) : y ∈ point (deletion L {u}) x := by
  have hxL := rz_ground_del_sub L u hx
  rw [mem_point_iff (rz_del_clutter hL u) (rz_del_binary hbin u) hx]
  refine ⟨hy, fun B' hB' => ?_⟩
  obtain ⟨B, hB, rfl⟩ := rz_blocker_del hB'
  have hxu : x ≠ u := fun e => rz_not_mem_ground_del L u (e ▸ hx)
  have hyu : y ≠ u := fun e => rz_not_mem_ground_del L u (e ▸ hy)
  rw [Finset.mem_erase, Finset.mem_erase]
  have := ((mem_point_iff hL hbin hxL).1 h).2 B hB
  tauto

private lemma rz_del_npts {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    (u : α) : npts (deletion L {u}) ≤ npts L := by
  refine rz_npts_le id (fun x hx => rz_ground_del_sub L u hx) ?_
  intro x hx y hy hxy
  have hyx : y ∈ point L x := by
    rw [id, id] at hxy
    rw [hxy]; exact mem_point_self L y
  exact (point_eq_of_mem (rz_del_clutter hL u) (rz_del_binary hbin u) hx
    (rz_del_point hL hbin hx hy hyx)).symm

private lemma rz_del_mW {L : Finset (Finset α)} (hL : IsClutter L) (hne : L ≠ {∅})
    (hbin : IsBinary L) {u : α} {w : α → ℕ} (hw : w u = 0) (hc : CritW L w) :
    mW L w ≤ mW (deletion L {u}) w := by
  unfold mW
  have hsupp := rz_del_ground_supp hL hne hw hc
  calc ∑ v ∈ ground L, w v * ∑ y ∈ point L v, w y
      = ∑ v ∈ ground (deletion L {u}), w v * ∑ y ∈ point L v, w y := by
        refine (Finset.sum_subset (rz_ground_del_sub L u) fun v hv hvD => ?_).symm
        have : w v = 0 := by
          by_contra h0; exact hvD (hsupp v hv (Nat.pos_of_ne_zero h0))
        simp [this]
    _ ≤ ∑ v ∈ ground (deletion L {u}), w v * ∑ y ∈ point (deletion L {u}) v, w y := by
        refine Finset.sum_le_sum fun v hv => Nat.mul_le_mul_left _ ?_
        have hvL := rz_ground_del_sub L u hv
        calc ∑ y ∈ point L v, w y = ∑ y ∈ (point L v).filter (fun y => 0 < w y), w y := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases h : 0 < w y
              · simp [h]
              · simp [h, Nat.eq_zero_of_not_pos h]
          _ ≤ ∑ y ∈ point (deletion L {u}) v, w y := by
              refine Finset.sum_le_sum_of_subset fun y hy => ?_
              rw [Finset.mem_filter] at hy
              have hyL := point_subset_ground hvL hy.1
              exact rz_del_point hL hbin hv (hsupp y hyL hy.2) hy.1

private lemma rz_del_sum_ground_le (L : Finset (Finset α)) (u : α) (w : α → ℕ) :
    ∑ v ∈ ground (deletion L {u}), w v ≤ ∑ v ∈ ground L, w v :=
  Finset.sum_le_sum_of_subset (rz_ground_del_sub L u)

private lemma rz_del_sum_ground_eq {L : Finset (Finset α)} (hL : IsClutter L)
    (hne : L ≠ {∅}) {u : α} {w : α → ℕ} (hw : w u = 0) (hc : CritW L w) :
    ∑ v ∈ ground (deletion L {u}), w v = ∑ v ∈ ground L, w v := by
  refine Finset.sum_subset (rz_ground_del_sub L u) fun v hv hvD => ?_
  by_contra h0
  exact hvD (rz_del_ground_supp hL hne hw hc v hv (Nat.pos_of_ne_zero h0))

private lemma rz_del_noQ6 {L : Finset (Finset α)} (u : α) (h : ¬ HasQ6Minor L) :
    ¬ HasQ6Minor (deletion L {u}) := by
  rintro ⟨L', hm, f, hf⟩
  exact h ⟨L', Relation.ReflTransGen.head ⟨{u}, Or.inl rfl⟩ hm, f, hf⟩


/-! ## Replication of a single element -/

section Rep
variable {L : Finset (Finset α)} {x x' : α}

private lemma rz_mem_rep {A : Finset α} :
    A ∈ rep L x x' ↔ A ∈ L ∨ ∃ A0 ∈ L, x ∈ A0 ∧ A = insert x' (A0.erase x) := by
  unfold rep
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (h | ⟨A0, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A0, h1, h2, rfl⟩
  · rintro (h | ⟨A0, h1, h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A0, ⟨h1, h2⟩, rfl⟩

private lemma rz_nmem_of_mem (hx' : x' ∉ ground L) {A : Finset α} (hA : A ∈ L) : x' ∉ A :=
  fun h => hx' (mem_ground.2 ⟨A, hA, h⟩)

private lemma rz_ne (hx : x ∈ ground L) (hx' : x' ∉ ground L) : x ≠ x' := by
  rintro rfl; exact hx' hx

private lemma rz_mem_clone {A : Finset α} {y : α} :
    y ∈ insert x' (A.erase x) ↔ y = x' ∨ (y ≠ x ∧ y ∈ A) := by
  simp [Finset.mem_insert, Finset.mem_erase]

private lemma rz_clone_notin (hx' : x' ∉ ground L) {A : Finset α} :
    insert x' (A.erase x) ∉ L := fun h =>
  rz_nmem_of_mem hx' h (Finset.mem_insert_self _ _)

private lemma rz_clone_inj {A B : Finset α} (hx' : x' ∉ ground L) (hA : A ∈ L) (hB : B ∈ L)
    (hxA : x ∈ A) (hxB : x ∈ B) (h : insert x' (A.erase x) = insert x' (B.erase x)) :
    A = B := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [hxA, hxB]
  · have := Finset.ext_iff.1 h y
    rw [rz_mem_clone, rz_mem_clone] at this
    constructor
    · intro hyA
      rcases this.1 (Or.inr ⟨hy, hyA⟩) with h1 | h1
      · rw [h1] at hyA; exact absurd hyA (rz_nmem_of_mem hx' hA)
      · exact h1.2
    · intro hyB
      rcases this.2 (Or.inr ⟨hy, hyB⟩) with h1 | h1
      · rw [h1] at hyB; exact absurd hyB (rz_nmem_of_mem hx' hB)
      · exact h1.2

private lemma rz_rep_sum (hx' : x' ∉ ground L) (g : Finset α → ℕ) :
    ∑ A ∈ rep L x x', g A =
      ∑ A ∈ L, g A + ∑ A ∈ L.filter (fun A => x ∈ A), g (insert x' (A.erase x)) := by
  unfold rep
  rw [Finset.sum_union, Finset.sum_image]
  · intro A hA B hB h
    rw [Finset.mem_coe, Finset.mem_filter] at hA hB
    exact rz_clone_inj hx' hA.1 hB.1 hA.2 hB.2 h
  · rw [Finset.disjoint_left]
    intro A hA hA2
    rw [Finset.mem_image] at hA2
    obtain ⟨A0, -, rfl⟩ := hA2
    exact rz_clone_notin hx' hA

private lemma rz_rep_ground (hx : x ∈ ground L) (hx' : x' ∉ ground L) :
    ground (rep L x x') = insert x' (ground L) := by
  ext y
  rw [mem_ground, Finset.mem_insert, mem_ground]
  constructor
  · rintro ⟨A, hA, hyA⟩
    rcases rz_mem_rep.1 hA with hA | ⟨A0, hA0, hxA0, rfl⟩
    · exact Or.inr ⟨A, hA, hyA⟩
    · rcases rz_mem_clone.1 hyA with h | h
      · exact Or.inl h
      · exact Or.inr ⟨A0, hA0, h.2⟩
  · rintro (rfl | ⟨A, hA, hyA⟩)
    · obtain ⟨A, hA, hxA⟩ := mem_ground.1 hx
      exact ⟨_, rz_mem_rep.2 (Or.inr ⟨A, hA, hxA, rfl⟩), Finset.mem_insert_self _ _⟩
    · exact ⟨A, rz_mem_rep.2 (Or.inl hA), hyA⟩

private lemma rz_rep_clutter (hL : IsClutter L) (hx' : x' ∉ ground L) :
    IsClutter (rep L x x') := by
  intro A hA B hB hAB
  rcases rz_mem_rep.1 hA with hA | ⟨A0, hA0, hxA0, rfl⟩ <;>
    rcases rz_mem_rep.1 hB with hB | ⟨B0, hB0, hxB0, rfl⟩
  · exact hL A hA B hB hAB
  · exfalso
    have hsub : A ⊆ B0 := by
      intro y hy
      rcases rz_mem_clone.1 (hAB hy) with h | h
      · rw [h] at hy; exact absurd hy (rz_nmem_of_mem hx' hA)
      · exact h.2
    have := hL A hA B0 hB0 hsub
    subst this
    have hxin := hAB hxB0
    rcases rz_mem_clone.1 hxin with h | h
    · exact rz_nmem_of_mem hx' hA (h ▸ hxB0)
    · exact h.1 rfl
  · exfalso
    exact rz_nmem_of_mem hx' hB (hAB (Finset.mem_insert_self _ _))
  · have hsub : A0 ⊆ B0 := by
      intro y hy
      by_cases hyx : y = x
      · exact hyx ▸ hxB0
      · rcases rz_mem_clone.1 (hAB (rz_mem_clone.2 (Or.inr ⟨hyx, hy⟩))) with h | h
        · rw [h] at hy; exact absurd hy (rz_nmem_of_mem hx' hA0)
        · exact h.2
    rw [hL A0 hA0 B0 hB0 hsub]

/-- the blocker map `B ↦ B ∪ {x'}` if `x ∈ B`. -/
private def rzF (x x' : α) (B : Finset α) : Finset α := if x ∈ B then insert x' B else B

private lemma rz_mem_F_x' {B : Finset α} (hxx : x ≠ x') (hB : x' ∉ B) :
    x' ∈ rzF x x' B ↔ x ∈ B := by
  unfold rzF; split_ifs with h
  · simp [h]
  · simp [hB, h]

private lemma rz_mem_F_ne {B : Finset α} {z : α} (hz : z ≠ x') :
    z ∈ rzF x x' B ↔ z ∈ B := by
  unfold rzF; split_ifs <;> simp [hz]

private lemma rz_F_meets {B : Finset α} (hx' : x' ∉ ground L) (hB : Meets L B) :
    Meets (rep L x x') (rzF x x' B) := by
  intro A hA
  rcases rz_mem_rep.1 hA with hA | ⟨A0, hA0, hxA0, rfl⟩
  · obtain ⟨y, hy⟩ := hB A hA
    rw [Finset.mem_inter] at hy
    have hyx' : y ≠ x' := fun e => rz_nmem_of_mem hx' hA (e ▸ hy.1)
    exact ⟨y, Finset.mem_inter.2 ⟨hy.1, (rz_mem_F_ne hyx').2 hy.2⟩⟩
  · obtain ⟨y, hy⟩ := hB A0 hA0
    rw [Finset.mem_inter] at hy
    by_cases hyx : y = x
    · subst hyx
      refine ⟨x', Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, ?_⟩⟩
      unfold rzF; rw [if_pos hy.2]; exact Finset.mem_insert_self _ _
    · have hyx' : y ≠ x' := fun e => rz_nmem_of_mem hx' hA0 (e ▸ hy.1)
      exact ⟨y, Finset.mem_inter.2 ⟨rz_mem_clone.2 (Or.inr ⟨hyx, hy.1⟩),
        (rz_mem_F_ne hyx').2 hy.2⟩⟩

private lemma rz_F_subset {B : Finset α} (hx : x ∈ ground L) (hx' : x' ∉ ground L)
    (hB : B ⊆ ground L) : rzF x x' B ⊆ ground (rep L x x') := by
  rw [rz_rep_ground hx hx']
  unfold rzF; split_ifs
  · exact Finset.insert_subset_insert _ hB
  · exact hB.trans (Finset.subset_insert _ _)

private lemma rz_rep_blocker_of (hx : x ∈ ground L) (hx' : x' ∉ ground L) {B : Finset α}
    (hB : B ∈ blocker L) : rzF x x' B ∈ blocker (rep L x x') := by
  have hxx := rz_ne hx hx'
  obtain ⟨hBG, hBM, hBmin⟩ := mem_blocker.1 hB
  have hx'B : x' ∉ B := fun h => hx' (hBG h)
  refine mem_blocker.2 ⟨rz_F_subset hx hx' hBG, rz_F_meets hx' hBM, ?_⟩
  intro B0 hB0 hB0M
  have hC : B0.erase x' ⊆ B := by
    intro z hz
    rw [Finset.mem_erase] at hz
    exact (rz_mem_F_ne hz.1).1 (hB0.1 hz.2)
  have hCM : Meets L (B0.erase x') := by
    intro A hA
    obtain ⟨y, hy⟩ := hB0M A (rz_mem_rep.2 (Or.inl hA))
    rw [Finset.mem_inter] at hy
    have hyx' : y ≠ x' := fun e => rz_nmem_of_mem hx' hA (e ▸ hy.1)
    exact ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_erase.2 ⟨hyx', hy.2⟩⟩⟩
  have hCeq : B0.erase x' = B := by
    by_contra hne
    exact hBmin _ (Finset.ssubset_iff_subset_ne.2 ⟨hC, hne⟩) hCM
  have hBB0 : B ⊆ B0 := hCeq ▸ Finset.erase_subset _ _
  by_cases hxB : x ∈ B
  · have hF : rzF x x' B = insert x' B := if_pos hxB
    have hx'B0 : x' ∉ B0 := by
      intro h
      apply hB0.2
      rw [hF]
      exact Finset.insert_subset h hBB0
    have hB0eq : B0 = B := by rw [← hCeq, Finset.erase_eq_of_notMem hx'B0]
    -- B.erase x does not meet L
    have hss : B.erase x ⊂ B := Finset.erase_ssubset hxB
    have hnm := hBmin _ hss
    unfold Meets at hnm
    push Not at hnm
    obtain ⟨A, hA, hAe⟩ := hnm
    have hxA : x ∈ A := by
      obtain ⟨y, hy⟩ := hBM A hA
      rw [Finset.mem_inter] at hy
      by_contra hxA
      have hyx : y ≠ x := fun e => hxA (e ▸ hy.1)
      exact Finset.not_nonempty_iff_eq_empty.2 hAe
        ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_erase.2 ⟨hyx, hy.2⟩⟩⟩
    obtain ⟨y, hy⟩ := hB0M _ (rz_mem_rep.2 (Or.inr ⟨A, hA, hxA, rfl⟩))
    rw [Finset.mem_inter, hB0eq] at hy
    rcases rz_mem_clone.1 hy.1 with h | h
    · exact hx'B (h ▸ hy.2)
    · exact Finset.not_nonempty_iff_eq_empty.2 hAe
        ⟨y, Finset.mem_inter.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, hy.2⟩⟩⟩
  · have hF : rzF x x' B = B := if_neg hxB
    rw [hF] at hB0
    exact (Finset.ssubset_iff_subset_ne.1 hB0).2 (le_antisymm (Finset.ssubset_iff_subset_ne.1 hB0).1 hBB0)

private lemma rz_rep_blocker (hx : x ∈ ground L) (hx' : x' ∉ ground L) {B'' : Finset α}
    (hB'' : B'' ∈ blocker (rep L x x')) : ∃ B ∈ blocker L, B'' = rzF x x' B := by
  have hxx := rz_ne hx hx'
  obtain ⟨hG, hM, hmin⟩ := mem_blocker.1 hB''
  rw [rz_rep_ground hx hx'] at hG
  -- x ∈ B'' ↔ x' ∈ B''
  have hiff : x ∈ B'' ↔ x' ∈ B'' := by
    constructor
    · intro hxB
      by_contra hx'B
      have hnm := hmin _ (Finset.erase_ssubset hxB)
      unfold Meets at hnm; push Not at hnm
      obtain ⟨A, hA, hAe⟩ := hnm
      obtain ⟨y, hy⟩ := hM A hA
      rw [Finset.mem_inter] at hy
      have hyx : y = x := by
        by_contra hyx
        exact Finset.not_nonempty_iff_eq_empty.2 hAe
          ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_erase.2 ⟨hyx, hy.2⟩⟩⟩
      subst hyx
      rcases rz_mem_rep.1 hA with hA | ⟨A0, -, -, rfl⟩
      · obtain ⟨z, hz⟩ := hM _ (rz_mem_rep.2 (Or.inr ⟨A, hA, hy.1, rfl⟩))
        rw [Finset.mem_inter] at hz
        rcases rz_mem_clone.1 hz.1 with h | h
        · exact hx'B (h ▸ hz.2)
        · exact Finset.not_nonempty_iff_eq_empty.2 hAe
            ⟨z, Finset.mem_inter.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, hz.2⟩⟩⟩
      · rcases rz_mem_clone.1 hy.1 with h | h
        · exact hxx h
        · exact h.1 rfl
    · intro hx'B
      by_contra hxB
      have hnm := hmin _ (Finset.erase_ssubset hx'B)
      unfold Meets at hnm; push Not at hnm
      obtain ⟨A, hA, hAe⟩ := hnm
      obtain ⟨y, hy⟩ := hM A hA
      rw [Finset.mem_inter] at hy
      have hyx : y = x' := by
        by_contra hyx
        exact Finset.not_nonempty_iff_eq_empty.2 hAe
          ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_erase.2 ⟨hyx, hy.2⟩⟩⟩
      subst hyx
      rcases rz_mem_rep.1 hA with hA | ⟨A0, hA0, hxA0, rfl⟩
      · exact rz_nmem_of_mem hx' hA hy.1
      · obtain ⟨z, hz⟩ := hM A0 (rz_mem_rep.2 (Or.inl hA0))
        rw [Finset.mem_inter] at hz
        have hzx' : z ≠ y := fun e => rz_nmem_of_mem hx' hA0 (e ▸ hz.1)
        have hzx : z ≠ x := fun e => hxB (e ▸ hz.2)
        exact Finset.not_nonempty_iff_eq_empty.2 hAe
          ⟨z, Finset.mem_inter.2 ⟨rz_mem_clone.2 (Or.inr ⟨hzx, hz.1⟩),
            Finset.mem_erase.2 ⟨hzx', hz.2⟩⟩⟩
  have hBG : B''.erase x' ⊆ ground L := by
    intro z hz
    rw [Finset.mem_erase] at hz
    rcases Finset.mem_insert.1 (hG hz.2) with h | h
    · exact absurd h hz.1
    · exact h
  have hBM : Meets L (B''.erase x') := by
    intro A hA
    obtain ⟨y, hy⟩ := hM A (rz_mem_rep.2 (Or.inl hA))
    rw [Finset.mem_inter] at hy
    have hyx' : y ≠ x' := fun e => rz_nmem_of_mem hx' hA (e ▸ hy.1)
    exact ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_erase.2 ⟨hyx', hy.2⟩⟩⟩
  have hFeq : B'' = rzF x x' (B''.erase x') := by
    unfold rzF
    by_cases hxB : x ∈ B''
    · rw [if_pos (Finset.mem_erase.2 ⟨hxx, hxB⟩), Finset.insert_erase (hiff.1 hxB)]
    · have hx'B : x' ∉ B'' := fun h => hxB (hiff.2 h)
      rw [if_neg (fun h => hxB (Finset.mem_of_mem_erase h)), Finset.erase_eq_of_notMem hx'B]
  refine ⟨B''.erase x', mem_blocker.2 ⟨hBG, hBM, ?_⟩, hFeq⟩
  intro B0 hB0 hB0M
  apply hmin (rzF x x' B0) _ (rz_F_meets hx' hB0M)
  rw [hFeq]
  obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.1 hB0
  obtain ⟨z, hzB, hzB0⟩ := Finset.exists_of_ssubset hB0
  have hzx' : z ≠ x' := (Finset.mem_erase.1 hzB).1
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
  · intro y hy
    by_cases hyx' : y = x'
    · subst hyx'
      unfold rzF at hy ⊢
      split_ifs at hy with h1
      · rw [if_pos (hsub h1)]; exact Finset.mem_insert_self _ _
      · exact absurd (hsub hy) (Finset.notMem_erase _ _)
    · exact (rz_mem_F_ne hyx').2 (hsub ((rz_mem_F_ne hyx').1 hy))
  · intro h
    apply hzB0
    have := (rz_mem_F_ne (x := x) hzx').2 hzB
    rw [← h] at this
    exact (rz_mem_F_ne hzx').1 this

private lemma rz_mem_blocker_rep (hx : x ∈ ground L) (hx' : x' ∉ ground L) {B'' : Finset α} :
    B'' ∈ blocker (rep L x x') ↔ ∃ B ∈ blocker L, B'' = rzF x x' B :=
  ⟨rz_rep_blocker hx hx', fun ⟨_, hB, h⟩ => h ▸ rz_rep_blocker_of hx hx' hB⟩

end Rep


section RepW
variable {L : Finset (Finset α)} {x x' : α}

private def rzP (x x' : α) (w' : α → ℕ) : α → ℕ := fun a => if a = x then w' x + w' x' else w' a

private lemma rz_P_eq (w' : α → ℕ) (v : α) :
    rzP x x' w' v = w' v + if v = x then w' x' else 0 := by
  unfold rzP; split_ifs with h
  · subst h; rfl
  · simp

private lemma rz_F_sum (hxx : x ≠ x') {B : Finset α} (hB : x' ∉ B) (w' : α → ℕ) :
    ∑ a ∈ rzF x x' B, w' a = ∑ a ∈ B, rzP x x' w' a := by
  simp only [rz_P_eq, Finset.sum_add_distrib, Finset.sum_ite_eq']
  unfold rzF
  split_ifs with h
  · rw [Finset.sum_insert hB]; ring
  · simp

private lemma rz_rep_binary (hx : x ∈ ground L) (hx' : x' ∉ ground L) (hbin : IsBinary L) :
    IsBinary (rep L x x') := by
  have hxx := rz_ne hx hx'
  intro A hA B'' hB''
  obtain ⟨B, hB, rfl⟩ := (rz_mem_blocker_rep hx hx').1 hB''
  have hx'B : x' ∉ B := fun h => hx' (blocker_subset_ground hB h)
  rcases rz_mem_rep.1 hA with hA | ⟨A0, hA0, hxA0, rfl⟩
  · have : A ∩ rzF x x' B = A ∩ B := by
      ext z
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (rz_mem_F_ne (fun e => rz_nmem_of_mem hx' hA (by rw [← e]; exact h1))).1 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (rz_mem_F_ne (fun e => rz_nmem_of_mem hx' hA (by rw [← e]; exact h1))).2 h2⟩
    rw [this]; exact hbin A hA B hB
  · have hx'A0 := rz_nmem_of_mem hx' hA0
    have key := hbin A0 hA0 B hB
    unfold rzF
    split_ifs with hxB
    · have e : insert x' (A0.erase x) ∩ insert x' B = insert x' ((A0 ∩ B).erase x) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [e, Finset.card_insert_of_notMem (fun h => hx'A0 (Finset.mem_inter.1
        (Finset.mem_of_mem_erase h)).1), Finset.card_erase_of_mem
        (Finset.mem_inter.2 ⟨hxA0, hxB⟩)]
      have : 1 ≤ (A0 ∩ B).card :=
        Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hxA0, hxB⟩⟩
      rwa [Nat.sub_add_cancel this]
    · have e : insert x' (A0.erase x) ∩ B = A0 ∩ B := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1 ▸ h2) hx'B
          · exact ⟨h1.2, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr ⟨fun e => hxB (e ▸ h2), h1⟩, h2⟩
      rw [e]; exact key

private lemma rz_rep_bne (hx : x ∈ ground L) (hx' : x' ∉ ground L)
    (h : (blocker L).Nonempty) : (blocker (rep L x x')).Nonempty := by
  obtain ⟨B, hB⟩ := h
  exact ⟨_, rz_rep_blocker_of hx hx' hB⟩

private lemma rz_rep_bne_iff (hx : x ∈ ground L) (hx' : x' ∉ ground L) :
    (blocker (rep L x x')).Nonempty ↔ (blocker L).Nonempty := by
  refine ⟨fun ⟨B'', hB''⟩ => ?_, rz_rep_bne hx hx'⟩
  obtain ⟨B, hB, -⟩ := rz_rep_blocker hx hx' hB''
  exact ⟨B, hB⟩

private lemma rz_rep_tauW (hx : x ∈ ground L) (hx' : x' ∉ ground L) (w' : α → ℕ) :
    tauW (rep L x x') w' = tauW L (rzP x x' w') := by
  have hxx := rz_ne hx hx'
  refine rz_tauW_eq (rz_rep_bne_iff hx hx') ?_ ?_
  · intro B'' hB''
    obtain ⟨B, hB, rfl⟩ := rz_rep_blocker hx hx' hB''
    refine ⟨B, hB, (rz_F_sum hxx (fun h => hx' (blocker_subset_ground hB h)) w').ge⟩
  · intro B hB
    refine ⟨_, rz_rep_blocker_of hx hx' hB,
      (rz_F_sum hxx (fun h => hx' (blocker_subset_ground hB h)) w').le⟩

private lemma rz_split {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ) :
    ∀ a b : ℕ, ∑ i ∈ s, q i ≤ a + b → ∃ r : ι → ℕ, (∀ i, r i ≤ q i) ∧
      ∑ i ∈ s, r i ≤ a ∧ ∑ i ∈ s, (q i - r i) ≤ b := by
  induction s using Finset.induction_on with
  | empty => intro a b _; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp, by simp⟩
  | insert i s hi ih =>
    intro a b h
    rw [Finset.sum_insert hi] at h
    have key : ∃ c, c ≤ q i ∧ c ≤ a ∧ q i - c ≤ b ∧ ∑ j ∈ s, q j ≤ (a - c) + (b - (q i - c)) := by
      rcases le_total (q i) a with hqa | hqa
      · exact ⟨q i, le_rfl, hqa, by omega, by omega⟩
      · exact ⟨a, hqa, le_rfl, by omega, by omega⟩
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := key
    obtain ⟨r, hr1, hr2, hr3⟩ := ih _ _ hc4
    refine ⟨Function.update r i c, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hc1]
      · simp [Function.update_of_ne hj, hr1 j]
    · rw [Finset.sum_insert hi, Function.update_self]
      have : ∑ j ∈ s, Function.update r i c j = ∑ j ∈ s, r j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (fun e => hi (by rw [← e]; exact hj)) _ _
      omega
    · rw [Finset.sum_insert hi, Function.update_self]
      have : ∑ j ∈ s, (q j - Function.update r i c j) = ∑ j ∈ s, (q j - r j) :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (fun e => hi (by rw [← e]; exact hj))]
      omega

private lemma rz_rep_ld (hx' : x' ∉ ground L) (q : Finset α → ℕ) (y : α) :
    ∑ A ∈ (rep L x x').filter (fun A => y ∈ A), q A =
      ∑ A ∈ L, (if y ∈ A then q A else 0) +
        ∑ A ∈ L.filter (fun A => x ∈ A),
          (if y ∈ insert x' (A.erase x) then q (insert x' (A.erase x)) else 0) := by
  rw [rz_load, rz_rep_sum hx']

private lemma rz_rep_packsW (hx : x ∈ ground L) (hx' : x' ∉ ground L)
    (hne : (blocker L).Nonempty) (w' : α → ℕ) :
    PacksW (rep L x x') w' ↔ PacksW L (rzP x x' w') := by
  have hxx := rz_ne hx hx'
  rw [packsW_iff (rz_rep_bne hx hx' hne), packsW_iff hne, rz_rep_tauW hx hx']
  have hRg := rz_rep_ground hx hx'
  constructor
  · rintro ⟨q, hq, hv⟩
    refine ⟨fun A => q A + if x ∈ A then q (insert x' (A.erase x)) else 0, ?_, ?_⟩
    · intro y hy
      have hyx' : y ≠ x' := fun e => hx' (e ▸ hy)
      rw [rz_load]
      have e1 : ∑ A ∈ L, (if y ∈ A then
            q A + (if x ∈ A then q (insert x' (A.erase x)) else 0) else 0) =
          ∑ A ∈ L, (if y ∈ A then q A else 0) +
            ∑ A ∈ L.filter (fun A => x ∈ A), (if y ∈ A then q (insert x' (A.erase x)) else 0) := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases h1 : y ∈ A <;> by_cases h2 : x ∈ A <;> simp [h1, h2]
      rw [e1]
      by_cases hyx : y = x
      · subst hyx
        have h1 := hq y (hRg ▸ Finset.mem_insert_of_mem hy)
        have h2 := hq x' (hRg ▸ Finset.mem_insert_self _ _)
        rw [rz_rep_ld hx'] at h1 h2
        have e2 : ∑ A ∈ L.filter (fun A => y ∈ A),
            (if y ∈ insert x' (A.erase y) then q (insert x' (A.erase y)) else 0) = 0 :=
          Finset.sum_eq_zero fun A _ => by simp [hxx]
        have e3 : ∑ A ∈ L, (if x' ∈ A then q A else 0) = 0 :=
          Finset.sum_eq_zero fun A hA => by simp [rz_nmem_of_mem hx' hA]
        have e4 : ∑ A ∈ L.filter (fun A => y ∈ A),
            (if x' ∈ insert x' (A.erase y) then q (insert x' (A.erase y)) else 0) =
            ∑ A ∈ L.filter (fun A => y ∈ A), (if y ∈ A then q (insert x' (A.erase y)) else 0) :=
          Finset.sum_congr rfl fun A hA => by
            simp [(Finset.mem_filter.1 hA).2]
        rw [e2] at h1; rw [e3, e4] at h2
        unfold rzP; rw [if_pos rfl]; omega
      · have h1 := hq y (hRg ▸ Finset.mem_insert_of_mem hy)
        rw [rz_rep_ld hx'] at h1
        have e2 : ∑ A ∈ L.filter (fun A => x ∈ A),
            (if y ∈ insert x' (A.erase x) then q (insert x' (A.erase x)) else 0) =
            ∑ A ∈ L.filter (fun A => x ∈ A), (if y ∈ A then q (insert x' (A.erase x)) else 0) :=
          Finset.sum_congr rfl fun A _ => by
            by_cases h : y ∈ A <;> simp [rz_mem_clone, h, hyx, hyx']
        rw [e2] at h1
        unfold rzP; rw [if_neg hyx]; exact h1
    · rw [← hv, rz_rep_sum hx', Finset.sum_add_distrib, Finset.sum_filter]
  · rintro ⟨q, hq, hv⟩
    have hxld := hq x hx
    rw [rz_load] at hxld
    unfold rzP at hxld; rw [if_pos rfl] at hxld
    have hS : ∑ A ∈ L.filter (fun A => x ∈ A), q A ≤ w' x + w' x' := by
      rw [Finset.sum_filter]; exact hxld
    obtain ⟨r, hr, hra, hrb⟩ := rz_split _ q _ _ hS
    let q2 : Finset α → ℕ := fun A => if A ∈ L then (if x ∈ A then r A else q A) else
      (if x' ∈ A then q (insert x (A.erase x')) - r (insert x (A.erase x')) else 0)
    have hq2L : ∀ A ∈ L, q2 A = if x ∈ A then r A else q A := fun A hA => if_pos hA
    have hq2C : ∀ A ∈ L, x ∈ A → q2 (insert x' (A.erase x)) = q A - r A := by
      intro A hA hxA
      have hx'A := rz_nmem_of_mem hx' hA
      have e : insert x ((insert x' (A.erase x)).erase x') = A := by
        rw [Finset.erase_insert (fun h => hx'A (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hxA]
      simp only [q2, if_neg (rz_clone_notin hx' (x := x) (A := A)),
        if_pos (Finset.mem_insert_self _ _), e]
    refine ⟨q2, ?_, ?_⟩
    · intro y hy
      rw [rz_rep_ld hx']
      have eL : ∑ A ∈ L, (if y ∈ A then q2 A else 0) =
          ∑ A ∈ L, (if y ∈ A then (if x ∈ A then r A else q A) else 0) :=
        Finset.sum_congr rfl fun A hA => by rw [hq2L A hA]
      have eC : ∑ A ∈ L.filter (fun A => x ∈ A),
          (if y ∈ insert x' (A.erase x) then q2 (insert x' (A.erase x)) else 0) =
          ∑ A ∈ L.filter (fun A => x ∈ A),
            (if y ∈ insert x' (A.erase x) then q A - r A else 0) :=
        Finset.sum_congr rfl fun A hA => by
          rw [Finset.mem_filter] at hA; rw [hq2C A hA.1 hA.2]
      rw [eL, eC]
      rw [hRg, Finset.mem_insert] at hy
      by_cases hyx' : y = x'
      · subst hyx'
        have e1 : ∑ A ∈ L, (if y ∈ A then (if x ∈ A then r A else q A) else 0) = 0 :=
          Finset.sum_eq_zero fun A hA => by simp [rz_nmem_of_mem hx' hA]
        have e2 : ∑ A ∈ L.filter (fun A => x ∈ A),
            (if y ∈ insert y (A.erase x) then q A - r A else 0) =
            ∑ A ∈ L.filter (fun A => x ∈ A), (q A - r A) :=
          Finset.sum_congr rfl fun A _ => by simp
        rw [e1, e2]; omega
      · have hyL : y ∈ ground L := hy.resolve_left hyx'
        by_cases hyx : y = x
        · subst hyx
          have e1 : ∑ A ∈ L, (if y ∈ A then (if y ∈ A then r A else q A) else 0) =
              ∑ A ∈ L.filter (fun A => y ∈ A), r A := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun A _ => by split_ifs <;> rfl
          have e2 : ∑ A ∈ L.filter (fun A => y ∈ A),
              (if y ∈ insert x' (A.erase y) then q A - r A else 0) = 0 :=
            Finset.sum_eq_zero fun A _ => by simp [hxx]
          rw [e1, e2]; omega
        · have h1 := hq y hyL
          rw [rz_load] at h1
          unfold rzP at h1; rw [if_neg hyx] at h1
          refine le_trans (le_of_eq ?_) h1
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun A hA => ?_
          simp only [rz_mem_clone]
          have := hr A
          by_cases h1 : y ∈ A <;> by_cases h2 : x ∈ A <;> simp [h1, h2, hyx, hyx'] <;> omega
    · rw [← hv, rz_rep_sum hx']
      have eC : ∑ A ∈ L.filter (fun A => x ∈ A), q2 (insert x' (A.erase x)) =
          ∑ A ∈ L, (if x ∈ A then q A - r A else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A hA => ?_
        split_ifs with h
        · exact hq2C A hA h
        · rfl
      rw [eC, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [hq2L A hA]
      have := hr A
      split_ifs <;> omega

private lemma rz_rep_critW (hx : x ∈ ground L) (hx' : x' ∉ ground L) {w' : α → ℕ}
    (hc : CritW L (rzP x x' w')) : CritW (rep L x x') w' := by
  have hxx := rz_ne hx hx'
  intro v hv hwv
  rw [rz_rep_tauW hx hx']
  rw [rz_rep_ground hx hx', Finset.mem_insert] at hv
  by_cases hvx : v = x ∨ v = x'
  · have hpos : 0 < rzP x x' w' x := by
      unfold rzP; rw [if_pos rfl]; rcases hvx with rfl | rfl <;> omega
    obtain ⟨B, hB, hxB, hBw⟩ := hc x hx hpos
    have hx'B : x' ∉ B := fun h => hx' (blocker_subset_ground hB h)
    refine ⟨_, rz_rep_blocker_of hx hx' hB, ?_, by rw [rz_F_sum hxx hx'B]; exact hBw⟩
    unfold rzF; rw [if_pos hxB]
    rcases hvx with rfl | rfl
    · exact Finset.mem_insert_of_mem hxB
    · exact Finset.mem_insert_self _ _
  · push Not at hvx
    have hvL := hv.resolve_left hvx.2
    have hpos : 0 < rzP x x' w' v := by unfold rzP; rw [if_neg hvx.1]; exact hwv
    obtain ⟨B, hB, hvB, hBw⟩ := hc v hvL hpos
    have hx'B : x' ∉ B := fun h => hx' (blocker_subset_ground hB h)
    exact ⟨_, rz_rep_blocker_of hx hx' hB, (rz_mem_F_ne hvx.2).2 hvB,
      by rw [rz_F_sum hxx hx'B]; exact hBw⟩

private def rzπ (x x' : α) (z : α) : α := if z = x' then x else z

private lemma rz_mem_F_π (hxx : x ≠ x') {B : Finset α} (hB : x' ∉ B) (z : α) :
    z ∈ rzF x x' B ↔ rzπ x x' z ∈ B := by
  unfold rzπ
  split_ifs with h
  · subst h; exact rz_mem_F_x' hxx hB
  · exact rz_mem_F_ne h

private lemma rz_π_ground (hx : x ∈ ground L) (hx' : x' ∉ ground L) {z : α}
    (hz : z ∈ ground (rep L x x')) : rzπ x x' z ∈ ground L := by
  rw [rz_rep_ground hx hx', Finset.mem_insert] at hz
  unfold rzπ; split_ifs with h
  · exact hx
  · exact hz.resolve_left h

private lemma rz_rep_point (hL : IsClutter L) (hbin : IsBinary L) (hx : x ∈ ground L)
    (hx' : x' ∉ ground L) {v y : α} (hv : v ∈ ground (rep L x x'))
    (hy : y ∈ ground (rep L x x')) (h : rzπ x x' y ∈ point L (rzπ x x' v)) :
    y ∈ point (rep L x x') v := by
  have hxx := rz_ne hx hx'
  rw [mem_point_iff (rz_rep_clutter hL hx') (rz_rep_binary hx hx' hbin) hv]
  refine ⟨hy, fun B'' hB'' => ?_⟩
  obtain ⟨B, hB, rfl⟩ := rz_rep_blocker hx hx' hB''
  have hx'B : x' ∉ B := fun h => hx' (blocker_subset_ground hB h)
  rw [rz_mem_F_π hxx hx'B, rz_mem_F_π hxx hx'B]
  exact ((mem_point_iff hL hbin (rz_π_ground hx hx' hv)).1 h).2 B hB

private lemma rz_rep_npts (hL : IsClutter L) (hbin : IsBinary L) (hx : x ∈ ground L)
    (hx' : x' ∉ ground L) : npts (rep L x x') ≤ npts L := by
  refine rz_npts_le (rzπ x x') (fun z hz => rz_π_ground hx hx' hz) ?_
  intro v hv y hy hvy
  have h : rzπ x x' y ∈ point L (rzπ x x' v) := by rw [hvy]; exact mem_point_self _ _
  exact (point_eq_of_mem (rz_rep_clutter hL hx') (rz_rep_binary hx hx' hbin) hv
    (rz_rep_point hL hbin hx hx' hv hy h)).symm

private lemma rz_rep_PL (hL : IsClutter L) (hbin : IsBinary L) (hx : x ∈ ground L)
    (hx' : x' ∉ ground L) (w' : α → ℕ) {v : α} (hv : v ∈ ground (rep L x x')) :
    ∑ u ∈ point L (rzπ x x' v), rzP x x' w' u ≤ ∑ y ∈ point (rep L x x') v, w' y := by
  have hxx := rz_ne hx hx'
  have hpG : point L (rzπ x x' v) ⊆ ground L := point_subset_ground (rz_π_ground hx hx' hv)
  have hx'P : x' ∉ point L (rzπ x x' v) := fun h => hx' (hpG h)
  rw [← rz_F_sum hxx hx'P]
  refine Finset.sum_le_sum_of_subset fun y hy => ?_
  have hyπ := (rz_mem_F_π hxx hx'P y).1 hy
  have hyR : y ∈ ground (rep L x x') := by
    rw [rz_rep_ground hx hx']
    by_cases h : y = x'
    · rw [h]; exact Finset.mem_insert_self _ _
    · have e : rzπ x x' y = y := if_neg h
      rw [e] at hyπ
      exact Finset.mem_insert_of_mem (hpG hyπ)
  exact rz_rep_point hL hbin hx hx' hv hyR hyπ

private lemma rz_sum_P (G : Finset α) (hx : x ∈ G) (w' : α → ℕ) (P : α → ℕ) :
    ∑ v ∈ G, rzP x x' w' v * P v = ∑ v ∈ G, w' v * P v + w' x' * P x := by
  simp only [rz_P_eq, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    if_pos hx]

private lemma rz_rep_mW (hL : IsClutter L) (hbin : IsBinary L) (hx : x ∈ ground L)
    (hx' : x' ∉ ground L) (w' : α → ℕ) : mW L (rzP x x' w') ≤ mW (rep L x x') w' := by
  have hxx := rz_ne hx hx'
  unfold mW
  rw [rz_rep_ground hx hx', Finset.sum_insert hx']
  have hπx' : rzπ x x' x' = x := if_pos rfl
  have hRx' : x' ∈ ground (rep L x x') := by
    rw [rz_rep_ground hx hx']; exact Finset.mem_insert_self _ _
  have h1 := rz_rep_PL hL hbin hx hx' w' hRx'
  rw [hπx'] at h1
  have h2 : ∀ v ∈ ground L, ∑ u ∈ point L v, rzP x x' w' u ≤
      ∑ y ∈ point (rep L x x') v, w' y := by
    intro v hv
    have hvR : v ∈ ground (rep L x x') := by
      rw [rz_rep_ground hx hx']; exact Finset.mem_insert_of_mem hv
    have := rz_rep_PL hL hbin hx hx' w' hvR
    have hπv : rzπ x x' v = v := if_neg (fun e => hx' (by rw [← e]; exact hv))
    rwa [hπv] at this
  have e : ∑ v ∈ ground L, rzP x x' w' v * ∑ u ∈ point L v, rzP x x' w' u =
      ∑ v ∈ ground L, w' v * ∑ u ∈ point L v, rzP x x' w' u +
        w' x' * ∑ u ∈ point L x, rzP x x' w' u :=
    rz_sum_P _ hx w' (fun v => ∑ u ∈ point L v, rzP x x' w' u)
  rw [e]
  have h3 := Finset.sum_le_sum fun v hv => Nat.mul_le_mul_left (w' v) (h2 v hv)
  have h4 := Nat.mul_le_mul_left (w' x') h1
  omega

private lemma rz_rep_sum_ground (hx : x ∈ ground L) (hx' : x' ∉ ground L) (w' : α → ℕ) :
    ∑ v ∈ ground (rep L x x'), w' v = ∑ v ∈ ground L, rzP x x' w' v := by
  rw [rz_rep_ground hx hx', Finset.sum_insert hx']
  simp only [rz_P_eq w' _, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hx]
  ring

private lemma rz_rep_ne (hx : x ∈ ground L) : rep L x x' ≠ {∅} := by
  intro h
  obtain ⟨A, hA, hxA⟩ := mem_ground.1 hx
  have : A ∈ rep L x x' := rz_mem_rep.2 (Or.inl hA)
  rw [h, Finset.mem_singleton] at this
  subst this
  exact Finset.notMem_empty _ hxA

end RepW


/-! ## Realization of `L_w` by iterated deletion and replication -/

private lemma rz_critW_congr {L : Finset (Finset α)} {w w' : α → ℕ}
    (h : ∀ v ∈ ground L, w v = w' v) (hc : CritW L w) : CritW L w' := by
  intro v hv hpos
  rw [← h v hv] at hpos
  obtain ⟨B, hB, hvB, hBw⟩ := hc v hv hpos
  refine ⟨B, hB, hvB, ?_⟩
  rw [← tauW_congr h, ← hBw]
  exact Finset.sum_congr rfl fun a ha => (h a (blocker_subset_ground hB ha)).symm

private lemma rz_mW_congr {L : Finset (Finset α)} {w w' : α → ℕ}
    (h : ∀ v ∈ ground L, w v = w' v) : mW L w = mW L w' := by
  unfold mW
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h v hv]
  congr 1
  exact Finset.sum_congr rfl fun a ha => h a (point_subset_ground hv ha)

private lemma rz_sum_congr {L : Finset (Finset α)} {w w' : α → ℕ}
    (h : ∀ v ∈ ground L, w v = w' v) : ∑ v ∈ ground L, w v = ∑ v ∈ ground L, w' v :=
  Finset.sum_congr rfl h

private lemma rz_ground_mb_sub (L : Finset (Finset α)) : ground (mb L) ⊆ ground L := by
  intro v hv
  obtain ⟨B, hB, hvB⟩ := mem_ground.1 hv
  exact blocker_subset_ground (mem_mb.1 hB).1 hvB

private lemma rz_critical_of_critW {L : Finset (Finset α)} (hc : CritW L (fun _ => 1)) :
    IsCritical L := by
  unfold IsCritical
  refine Finset.Subset.antisymm (rz_ground_mb_sub L) fun v hv => ?_
  obtain ⟨B, hB, hvB, hBw⟩ := hc v hv Nat.one_pos
  rw [tauW_one] at hBw
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hBw
  exact mem_ground.2 ⟨B, mem_mb.2 ⟨hB, hBw⟩, hvB⟩

private lemma rz_mW_one (L : Finset (Finset α)) : mW L (fun _ => 1) = msum L := by
  simp [mW, msum]

private def RzGood (L : Finset (Finset α)) (w : α → ℕ) (L' : Finset (Finset α)) : Prop :=
  IsClutter L' ∧ IsBinary L' ∧ (¬ HasQ6Minor L → ¬ HasQ6Minor L') ∧ L' ≠ {∅} ∧
    npts L' ≤ npts L ∧ (PacksW L' (fun _ => 1) ↔ PacksW L w) ∧ tau L' = tauW L w ∧
    (ground L').card ≤ ∑ u ∈ ground L, w u ∧
    (CritW L w → IsCritical L' ∧ (ground L').card = ∑ u ∈ ground L, w u ∧ mW L w ≤ msum L')

private def rzμ (L : Finset (Finset α)) (w : α → ℕ) : ℕ :=
  ∑ u ∈ ground L, if w u = 0 then 1 else w u - 1

private lemma rz_realize [Infinite α] : ∀ (n : ℕ) (L : Finset (Finset α)) (w : α → ℕ),
    rzμ L w = n → IsClutter L → IsBinary L → L ≠ {∅} → ∃ L', RzGood L w L' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L w hn hL hbin hne
  by_cases h0 : ∃ u ∈ ground L, w u = 0
  · obtain ⟨u, hu, hwu⟩ := h0
    have hlt : rzμ (deletion L {u}) w < n := by
      rw [← hn]
      unfold rzμ
      have h1 : ∑ v ∈ ground (deletion L {u}), (if w v = 0 then 1 else w v - 1) ≤
          ∑ v ∈ (ground L).erase u, (if w v = 0 then 1 else w v - 1) := by
        refine Finset.sum_le_sum_of_subset fun v hv => Finset.mem_erase.2 ⟨?_, ?_⟩
        · rintro rfl; exact rz_not_mem_ground_del L v hv
        · exact rz_ground_del_sub L u hv
      have h2 := Finset.add_sum_erase (ground L) (fun v => if w v = 0 then 1 else w v - 1) hu
      simp only [hwu, if_pos] at h2
      omega
    obtain ⟨L', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
      ih _ hlt (deletion L {u}) w rfl (rz_del_clutter hL u) (rz_del_binary hbin u)
        (rz_del_ne hL hne u)
    refine ⟨L', g1, g2, fun h => g3 (rz_del_noQ6 u h), g4, g5.trans (rz_del_npts hL hbin u),
      g6.trans (rz_del_packsW hL hne hwu), g7.trans (rz_del_tauW hL hne hwu),
      g8.trans (rz_del_sum_ground_le L u w), fun hc => ?_⟩
    obtain ⟨c1, c2, c3⟩ := g9 (rz_del_critW hL hne hwu hc)
    exact ⟨c1, c2.trans (rz_del_sum_ground_eq hL hne hwu hc),
      (rz_del_mW hL hne hbin hwu hc).trans c3⟩
  push Not at h0
  by_cases h2 : ∃ u ∈ ground L, 2 ≤ w u
  · obtain ⟨u, hu, hwu⟩ := h2
    obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset (ground L)
    have huu : u ≠ u' := rz_ne hu hu'
    let w1 : α → ℕ := fun a => if a = u' then 1 else if a = u then w u - 1 else w a
    have hagree : ∀ v ∈ ground L, rzP u u' w1 v = w v := by
      intro v hv
      have hvu' : v ≠ u' := fun e => hu' (e ▸ hv)
      unfold rzP
      by_cases hvu : v = u
      · rw [hvu]; simp [w1, huu]; omega
      · simp only [w1, if_neg hvu, if_neg hvu']
    have hlt : rzμ (rep L u u') w1 < n := by
      rw [← hn]
      unfold rzμ
      rw [rz_rep_ground hu hu', Finset.sum_insert hu']
      have e1 : (if w1 u' = 0 then 1 else w1 u' - 1) = 0 := by simp [w1]
      have e2 := Finset.add_sum_erase (ground L) (fun v => if w1 v = 0 then 1 else w1 v - 1) hu
      have e3 := Finset.add_sum_erase (ground L) (fun v => if w v = 0 then 1 else w v - 1) hu
      have e4 : ∑ v ∈ (ground L).erase u, (if w1 v = 0 then 1 else w1 v - 1) =
          ∑ v ∈ (ground L).erase u, (if w v = 0 then 1 else w v - 1) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.mem_erase] at hv
        have hvu' : v ≠ u' := fun e => hu' (e ▸ hv.2)
        simp only [w1, if_neg hvu', if_neg hv.1]
      have e5 : w1 u = w u - 1 := by simp [w1, huu]
      rw [e5] at e2
      rw [e1, ← e2, e4, ← e3]
      have : w u ≠ 0 := by omega
      simp only [if_neg this, if_neg (show w u - 1 ≠ 0 by omega)]
      omega
    obtain ⟨L', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
      ih _ hlt (rep L u u') w1 rfl (rz_rep_clutter hL hu') (rz_rep_binary hu hu' hbin)
        (rz_rep_ne hu)
    have hbne := blocker_nonempty hL hne
    refine ⟨L', g1, g2, fun h => g3 (fun h' => h (hasQ6Minor_of_rep L hL u u' hu hu' h')), g4,
      g5.trans (rz_rep_npts hL hbin hu hu'), ?_, ?_, ?_, fun hc => ?_⟩
    · rw [g6, rz_rep_packsW hu hu' hbne, packsW_congr hagree]
    · rw [g7, rz_rep_tauW hu hu', tauW_congr hagree]
    · rw [← rz_sum_congr hagree, ← rz_rep_sum_ground hu hu']; exact g8
    · have hc1 : CritW (rep L u u') w1 :=
        rz_rep_critW hu hu' (rz_critW_congr (fun v hv => (hagree v hv).symm) hc)
      obtain ⟨c1, c2, c3⟩ := g9 hc1
      refine ⟨c1, by rw [c2, rz_rep_sum_ground hu hu', rz_sum_congr hagree], ?_⟩
      rw [← rz_mW_congr hagree]
      exact (rz_rep_mW hL hbin hu hu' w1).trans c3
  · push Not at h2
    have h1 : ∀ v ∈ ground L, (fun _ => 1) v = w v := by
      intro v hv; have := h0 v hv; have := h2 v hv; simp only; omega
    refine ⟨L, hL, hbin, id, hne, le_rfl, packsW_congr h1, ?_, ?_, fun hc => ?_⟩
    · rw [← tauW_congr h1, tauW_one]
    · rw [← rz_sum_congr h1]; simp
    · refine ⟨rz_critical_of_critW (rz_critW_congr (fun v hv => (h1 v hv).symm) hc), ?_, ?_⟩
      · rw [← rz_sum_congr h1]; simp
      · rw [← rz_mW_congr h1, rz_mW_one]

private lemma rz_realize' [Infinite α] (L : Finset (Finset α)) (w : α → ℕ) (hL : IsClutter L)
    (hbin : IsBinary L) (hne : L ≠ {∅}) : ∃ L', RzGood L w L' :=
  rz_realize _ L w rfl hL hbin hne


/-! ## Selecting the minimal counterexample -/

private lemma rz_point_card_le {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    (hc : IsCritical L) {v : α} (hv : v ∈ ground L) : (point L v).card ≤ tau L := by
  obtain ⟨B, hB, hvB⟩ := exists_mb_of_critical hc hv
  rw [mem_mb] at hB
  rw [← hB.2]
  exact Finset.card_le_card (point_subset_of_mem_blocker hL hbin hB.1 hvB)

private lemma rz_card_ground_le {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    (hc : IsCritical L) : (ground L).card ≤ tau L * npts L := by
  have hsub : ground L ⊆ ((ground L).image (point L)).biUnion id := by
    intro v hv
    rw [Finset.mem_biUnion]
    exact ⟨point L v, Finset.mem_image_of_mem _ hv, mem_point_self L v⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have := Finset.sum_le_card_nsmul ((ground L).image (point L)) (fun P => (id P).card) (tau L)
    (by
      intro P hP
      rw [Finset.mem_image] at hP
      obtain ⟨v, hv, rfl⟩ := hP
      exact rz_point_card_le hL hbin hc hv)
  rw [smul_eq_mul] at this
  unfold npts
  rw [mul_comm]
  exact this

private lemma rz_msum_le {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    (hc : IsCritical L) : msum L ≤ (ground L).card * tau L := by
  have := Finset.sum_le_card_nsmul (ground L) (fun v => (point L v).card) (tau L)
    (fun v hv => rz_point_card_le hL hbin hc hv)
  rw [smul_eq_mul] at this
  exact this

private lemma rz_not_mengerian {L : Finset (Finset α)} (hne : L ≠ {∅})
    (hp : ¬ PacksW L (fun _ => 1)) : ¬ IsMengerian L := by
  rw [isMengerian_iff]
  rintro (h | h)
  · exact hne h
  · exact hp (h _)

private lemma rz_sum_ind (B : Finset α) (v : α) :
    ∑ a ∈ B, (if a = v then 0 else 1) = (B.erase v).card := by
  by_cases hv : v ∈ B
  · rw [← Finset.add_sum_erase B _ hv, if_pos rfl, zero_add, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun a ha => if_neg (Finset.ne_of_mem_erase ha)
  · rw [Finset.erase_eq_of_notMem hv, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun a ha => if_neg (fun e => hv (by rw [← e]; exact ha))

theorem solution_inner {β : Type*} [DecidableEq β] [Infinite β] (L : Finset (Finset β))
    (hL : IsClutter L) (hbin : IsBinary L) (hQ6 : ¬ HasQ6Minor L) (hM : ¬ IsMengerian L) :
    ∃ L' : Finset (Finset β), MinCE L' := by
  classical
  -- (5.3): minimise the number of points
  have hex1 : ∃ n, ∃ L0 : Finset (Finset β), (IsClutter L0 ∧ IsBinary L0 ∧ ¬ HasQ6Minor L0 ∧
      ¬ IsMengerian L0) ∧ npts L0 = n := ⟨_, L, ⟨hL, hbin, hQ6, hM⟩, rfl⟩
  obtain ⟨L1, ⟨hL1, hb1, hq1, hm1⟩, hn1⟩ := Nat.find_spec hex1
  have hNmin : ∀ L0 : Finset (Finset β), IsClutter L0 → IsBinary L0 → ¬ HasQ6Minor L0 →
      ¬ IsMengerian L0 → Nat.find hex1 ≤ npts L0 :=
    fun L0 a b c d => Nat.find_min' hex1 ⟨L0, ⟨a, b, c, d⟩, rfl⟩
  set N := Nat.find hex1 with hN
  rw [isMengerian_iff] at hm1
  push Not at hm1
  obtain ⟨hne1, w1, hw1⟩ := hm1
  -- the class Q of non-packing clutters with at most N points
  let Q : Finset (Finset β) → Prop := fun L0 => IsClutter L0 ∧ IsBinary L0 ∧
    ¬ HasQ6Minor L0 ∧ L0 ≠ {∅} ∧ ¬ PacksW L0 (fun _ => 1) ∧ npts L0 ≤ N
  have hQ_npts : ∀ L0, Q L0 → npts L0 = N := fun L0 h =>
    le_antisymm h.2.2.2.2.2 (hNmin L0 h.1 h.2.1 h.2.2.1 (rz_not_mengerian h.2.2.2.1 h.2.2.2.2.1))
  -- realizing a bad weight on a member of Q (or on L1) gives a member of Q
  have hreal : ∀ L0 : Finset (Finset β), IsClutter L0 → IsBinary L0 → ¬ HasQ6Minor L0 →
      L0 ≠ {∅} → npts L0 ≤ N → ∀ w : β → ℕ, ¬ PacksW L0 w →
      ∃ L', Q L' ∧ tau L' = tauW L0 w ∧ (ground L').card ≤ ∑ u ∈ ground L0, w u ∧
        (CritW L0 w → IsCritical L' ∧ (ground L').card = ∑ u ∈ ground L0, w u ∧
          mW L0 w ≤ msum L') := by
    intro L0 a b c d e w hw
    obtain ⟨L', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := rz_realize' L0 w a b d
    exact ⟨L', ⟨g1, g2, g3 c, g4, fun h => hw (g6.1 h), g5.trans e⟩, g7, g8, g9⟩
  obtain ⟨L2, hQ2, -, -, -⟩ := hreal L1 hL1 hb1 hq1 hne1 hn1.le w1 hw1
  -- (5.5): minimise τ
  have hex2 : ∃ t, ∃ L0, Q L0 ∧ tau L0 = t := ⟨_, L2, hQ2, rfl⟩
  have hTmin : ∀ L0, Q L0 → Nat.find hex2 ≤ tau L0 :=
    fun L0 h => Nat.find_min' hex2 ⟨L0, h, rfl⟩
  obtain ⟨L3, hQ3, hT3⟩ := Nat.find_spec hex2
  set T := Nat.find hex2 with hT
  -- (5.6): criticality
  have hcritex : ∀ k, ∀ L0, Q L0 → tau L0 = T → (ground L0).card = k →
      ∃ L', Q L' ∧ tau L' = T ∧ IsCritical L' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro L0 hQ0 hT0 hk
    by_cases hc : IsCritical L0
    · exact ⟨L0, hQ0, hT0, hc⟩
    obtain ⟨a, b, c, d, e, f⟩ := hQ0
    have hnot : ¬ ground L0 ⊆ ground (mb L0) := fun h =>
      hc (Finset.Subset.antisymm (rz_ground_mb_sub L0) h)
    obtain ⟨v, hv, hvmb⟩ := Finset.not_subset.1 hnot
    let w : β → ℕ := fun x => if x = v then 0 else 1
    have hbne := blocker_nonempty a d
    have hsumB : ∀ B, ∑ x ∈ B, w x = (B.erase v).card := fun B => rz_sum_ind B v
    have htauW : tauW L0 w = tau L0 := by
      obtain ⟨B0, hB0, -⟩ := exists_mem_mb hbne
      have hvB0 : v ∉ B0 := fun h => hvmb (mem_ground.2 ⟨B0, hB0, h⟩)
      rw [mem_mb] at hB0
      have h1 := tauW_le w hB0.1
      rw [hsumB, Finset.erase_eq_of_notMem hvB0, hB0.2] at h1
      obtain ⟨B1, hB1, h2⟩ := exists_tauW w hbne
      rw [hsumB] at h2
      have h3 := tau_le_card hB1
      by_cases hvB1 : v ∈ B1
      · have h4 : B1.card ≠ tau L0 := fun h =>
          hvmb (mem_ground.2 ⟨B1, mem_mb.2 ⟨hB1, h⟩, hvB1⟩)
        rw [Finset.card_erase_of_mem hvB1] at h2
        omega
      · rw [Finset.erase_eq_of_notMem hvB1] at h2
        omega
    have hnp : ¬ PacksW L0 w := by
      intro hp
      rw [packsW_iff hbne] at hp
      obtain ⟨q, hq, hv'⟩ := hp
      apply e
      refine packsW_of_le hbne q (fun y hy => (hq y hy).trans ?_) ?_
      · show w y ≤ 1
        simp only [w]; split_ifs <;> omega
      · rw [tauW_one, hv', htauW]
    obtain ⟨L', hQ', hT', hcard, -⟩ := hreal L0 a b c d f w hnp
    have hsum : ∑ u ∈ ground L0, w u = (ground L0).card - 1 := by
      rw [hsumB, Finset.card_erase_of_mem hv]
    have hpos : 0 < (ground L0).card := Finset.card_pos.2 ⟨v, hv⟩
    exact ih _ (by omega) L' hQ' (by rw [hT', htauW, hT0]) rfl
  obtain ⟨L4, hQ4, hT4, hc4⟩ := hcritex _ L3 hQ3 hT3 rfl
  have hbound : ∀ L0, Q L0 → tau L0 = T → IsCritical L0 → (ground L0).card ≤ T * N := by
    intro L0 hQ0 hT0 hc0
    have := rz_card_ground_le hQ0.1 hQ0.2.1 hc0
    rw [hT0] at this
    exact this.trans (Nat.mul_le_mul_left _ hQ0.2.2.2.2.2)
  -- (5.7): maximise |E(L)|
  let P3 : ℕ → Prop := fun e => ∃ L0, Q L0 ∧ tau L0 = T ∧ IsCritical L0 ∧ (ground L0).card = e
  have hP3 : P3 (Nat.findGreatest P3 (T * N)) :=
    Nat.findGreatest_spec (hbound L4 hQ4 hT4 hc4) ⟨L4, hQ4, hT4, hc4, rfl⟩
  set E := Nat.findGreatest P3 (T * N) with hE
  obtain ⟨L5, hQ5, hT5, hc5, hE5⟩ := hP3
  have hmbound : ∀ L0, Q L0 → tau L0 = T → IsCritical L0 → (ground L0).card = E →
      msum L0 ≤ E * T := by
    intro L0 hQ0 hT0 hc0 hE0
    have := rz_msum_le hQ0.1 hQ0.2.1 hc0
    rwa [hE0, hT0] at this
  -- (5.8): maximise m(L)
  let P4 : ℕ → Prop := fun m => ∃ L0, Q L0 ∧ tau L0 = T ∧ IsCritical L0 ∧
    (ground L0).card = E ∧ msum L0 = m
  have hP4 : P4 (Nat.findGreatest P4 (E * T)) :=
    Nat.findGreatest_spec (hmbound L5 hQ5 hT5 hc5 hE5) ⟨L5, hQ5, hT5, hc5, hE5, rfl⟩
  set M := Nat.findGreatest P4 (E * T) with hM'
  obtain ⟨L6, hQ6', hT6, hc6, hE6, hM6⟩ := hP4
  obtain ⟨a6, b6, c6, d6, e6, f6⟩ := hQ6'
  refine ⟨L6, ⟨a6, b6, c6, d6, e6, ?_, ?_, hc6, ?_, ?_⟩⟩
  · -- smaller_mengerian
    intro L' h1 h2 h3 h4
    by_contra hM''
    have := hNmin L' h1 h2 h3 hM''
    have := hQ_npts L6 ⟨a6, b6, c6, d6, e6, f6⟩
    omega
  · -- tau_min
    intro w hw
    by_contra hp
    obtain ⟨L', hQ', hT', -⟩ := hreal L6 a6 b6 c6 d6 f6 w hp
    have := hTmin L' hQ'
    omega
  · -- ground_max
    intro w hw hcw hlt
    by_contra hp
    obtain ⟨L', hQ', hT', -, hcrit⟩ := hreal L6 a6 b6 c6 d6 f6 w hp
    obtain ⟨c1, c2, -⟩ := hcrit hcw
    have hT'' : tau L' = T := by rw [hT', hw, hT6]
    have := Nat.le_findGreatest (P := P3) (hbound L' hQ' hT'' c1) ⟨L', hQ', hT'', c1, rfl⟩
    rw [← hE, c2] at this
    omega
  · -- m_max
    intro w hw hcw heq hlt
    by_contra hp
    obtain ⟨L', hQ', hT', -, hcrit⟩ := hreal L6 a6 b6 c6 d6 f6 w hp
    obtain ⟨c1, c2, c3⟩ := hcrit hcw
    have hT'' : tau L' = T := by rw [hT', hw, hT6]
    have hE' : (ground L').card = E := by rw [c2, heq, hE6]
    have := Nat.le_findGreatest (P := P4) (hmbound L' hQ' hT'' c1 hE') ⟨L', hQ', hT'', c1, hE', rfl⟩
    rw [← hM'] at this
    omega

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {β : Type*} [DecidableEq β] [Infinite β] (L : Finset (Finset β))
    (hL : IsClutter L) (hbin : IsBinary L) (hQ6 : ¬ HasQ6Minor L) (hM : ¬ IsMengerian L) :
    ∃ L' : Finset (Finset β), MinCE L' := by
  exact SeymourMFMC.Binary.solution_inner L hL hbin hQ6 hM
