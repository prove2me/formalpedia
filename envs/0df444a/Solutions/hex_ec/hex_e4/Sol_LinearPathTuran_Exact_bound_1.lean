-- Prove2me | solution 1 for LinearPathTuran.Exact.bound_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:35:24.015962+00:00
-- url     : https://prove2.me/submissions/50a5c552-ac0d-4400-ae29-8b130ff62089

import Definitions.hex_3e.hex_4b.Def_LinearPathTuran_Exact_Setting

open Finset LinearPathTuran.Exact

namespace LinearPathTuran.Exact

variable {n k ℓ : ℕ}

private def incident (F : Finset (Finset (Fin n))) (x : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (fun E => x ∈ E)

private theorem mem_incident {F : Finset (Finset (Fin n))} {x : Fin n} {E : Finset (Fin n)} :
    E ∈ incident F x ↔ E ∈ F ∧ x ∈ E := mem_filter

/-- Erasing both fixed vertices injects the pair's incident edges into a smaller powerset. -/
private theorem pair_degree_le {s : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : ∀ E ∈ F, E ⊆ s ∧ #E = k)
    {x y : Fin n} (hx : x ∈ s) (hy : y ∈ s) (hyx : y ≠ x) :
    #(incident (incident F x) y) ≤ (#s - 2).choose (k - 2) := by
  have trim_card (E : Finset (Fin n)) (hxE : x ∈ E) (hyE : y ∈ E) :
      #((E.erase x).erase y) = #E - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyE⟩), card_erase_of_mem hxE]
    omega
  rw [← trim_card s hx hy, ← card_powersetCard]
  refine card_le_card_of_injOn (fun E => (E.erase x).erase y) ?_ ?_
  · intro E hE
    have hEy := mem_incident.mp (Finset.mem_coe.mp hE)
    have hEx := mem_incident.mp hEy.1
    obtain ⟨hEs, hEk⟩ := hF E hEx.1
    refine mem_powersetCard.mpr ⟨?_, by rw [trim_card E hEx.2 hEy.2, hEk]⟩
    intro z hz
    simp only [mem_erase] at hz ⊢
    exact ⟨hz.1, hz.2.1, hEs hz.2.2⟩
  · intro E hE D hD hEq
    have hEy := mem_incident.mp (Finset.mem_coe.mp hE)
    have hEx := mem_incident.mp hEy.1
    have hDy := mem_incident.mp (Finset.mem_coe.mp hD)
    have hDx := mem_incident.mp hDy.1
    have h := congrArg (fun T : Finset (Fin n) => insert x (insert y T)) hEq
    simpa only [insert_erase (mem_erase.mpr ⟨hyx, hEy.2⟩), insert_erase hEx.2,
      insert_erase (mem_erase.mpr ⟨hyx, hDy.2⟩), insert_erase hDx.2] using h

private theorem degree_le_of_blocked {s B : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : ∀ E ∈ F, E ⊆ s ∧ #E = k) {x : Fin n}
    (hx : x ∈ s) (hxB : x ∉ B) (hBs : B ⊆ s)
    (hblock : ∀ E ∈ incident F x, ¬ Disjoint E B) :
    #(incident F x) ≤ #B * (#s - 2).choose (k - 2) := by
  classical
  calc
    #(incident F x) ≤ #(B.biUnion (fun y => incident (incident F x) y)) := by
      apply card_le_card
      intro E hE
      obtain ⟨y, hyE, hyB⟩ := Finset.not_disjoint_iff.mp (hblock E hE)
      exact mem_biUnion.mpr ⟨y, hyB, mem_incident.mpr ⟨hE, hyE⟩⟩
    _ ≤ ∑ y ∈ B, #(incident (incident F x) y) := card_biUnion_le
    _ ≤ ∑ _y ∈ B, (#s - 2).choose (k - 2) := by
      apply sum_le_sum
      intro y hy
      exact pair_degree_le hF hx (hBs hy) (fun h => hxB (h ▸ hy))
    _ = #B * (#s - 2).choose (k - 2) := by simp

/-- The path starts at a vertex `x`. Its edges lie in `insert x B`, with `x` in just the first edge. -/
private theorem grow_path {s : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hs : s.Nonempty) (hk : 2 ≤ k) (hF : ∀ E ∈ F, E ⊆ s ∧ #E = k)
    (hdegree : ∀ x ∈ s, (k - 1) * (ℓ - 1) * (#s - 2).choose (k - 2) < #(incident F x))
    (m : ℕ) (hm : m ≤ ℓ) :
    ∃ (x : Fin n) (B : Finset (Fin n)) (P : Fin m → Finset (Fin n)),
      x ∈ s ∧ x ∉ B ∧ B ⊆ s ∧ #B ≤ (k - 1) * m ∧
      (∀ i, P i ⊆ insert x B) ∧ (∀ i, x ∈ P i ↔ i.val = 0) ∧
      Function.Injective P ∧ (∀ i, P i ∈ F) ∧
      (∀ i j : Fin m, i.val + 1 = j.val → #(P i ∩ P j) = 1) ∧
      (∀ i j : Fin m, i.val + 1 < j.val → Disjoint (P i) (P j)) := by
  induction m with
  | zero =>
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, ∅, Fin.elim0, hx, notMem_empty x, empty_subset _, by simp,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨x, B, P, hx, hxB, hBs, hBcard, hPs, hPx, hinj, hmem, hadj, hfar⟩ :=
      ih (by omega)
    have hfresh : ∃ E ∈ incident F x, Disjoint E B := by
      by_contra! hn
      have hle := degree_le_of_blocked hF hx hxB hBs hn
      have hcard : #B ≤ (k - 1) * (ℓ - 1) :=
        hBcard.trans (Nat.mul_le_mul_left _ (by omega))
      exact (not_lt_of_ge (hle.trans (Nat.mul_le_mul_right _ hcard))) (hdegree x hx)
    obtain ⟨E, hEx, hEB⟩ := hfresh
    obtain ⟨hE, hxE⟩ := mem_incident.mp hEx
    obtain ⟨hEs, hEk⟩ := hF E hE
    have hEx' : (E.erase x).Nonempty := by
      rw [← card_pos, card_erase_of_mem hxE, hEk]
      omega
    obtain ⟨y, hy⟩ := hEx'
    obtain ⟨hyx, hyE⟩ := mem_erase.mp hy
    have hyB : y ∉ B := fun hyB => (Finset.disjoint_left.mp hEB) hyE hyB
    have hyP (i : Fin m) : y ∉ P i := by
      intro h
      exact (mem_insert.mp (hPs i h)).elim hyx hyB
    have hinter : ∀ (i : Fin m), x ∈ P i → E ∩ P i = {x} := by
      intro i hxi
      apply Subset.antisymm
      · intro z hz
        obtain ⟨hzE, hzP⟩ := mem_inter.mp hz
        rcases mem_insert.mp (hPs i hzP) with hzx | hzB
        · exact mem_singleton.mpr hzx
        · exact ((Finset.disjoint_left.mp hEB) hzE hzB).elim
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hxE, hxi⟩)
    have hdisj (i : Fin m) (hi : i.val ≠ 0) : Disjoint E (P i) := by
      apply Finset.disjoint_left.mpr
      intro z hzE hzP
      rcases mem_insert.mp (hPs i hzP) with rfl | hzB
      · exact hi ((hPx i).mp hzP)
      · exact (Finset.disjoint_left.mp hEB) hzE hzB
    refine ⟨y, B ∪ E.erase y, Fin.cons E P, hEs hyE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hyB]
    · exact union_subset hBs ((erase_subset _ _).trans hEs)
    · calc
        #(B ∪ E.erase y) ≤ #B + #(E.erase y) := card_union_le _ _
        _ ≤ (k - 1) * m + (k - 1) := by
          rw [card_erase_of_mem hyE, hEk]
          exact Nat.add_le_add_right hBcard _
        _ = (k - 1) * (m + 1) := by rw [Nat.mul_succ]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        intro z hz
        by_cases hzy : z = y
        · exact mem_insert.mpr (Or.inl hzy)
        · exact mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨hzy, hz⟩))
      · rw [Fin.cons_succ]
        intro z hz
        apply mem_insert_of_mem
        rcases mem_insert.mp (hPs j hz) with rfl | hzB
        · exact mem_union_right _ (mem_erase.mpr ⟨Ne.symm hyx, hxE⟩)
        · exact mem_union_left _ hzB
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hyE
      · simp [hyP]
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
        simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact (hyP j' (hij ▸ hyE)).elim
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact (hyP i' (hij.symm ▸ hyE)).elim
        · simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hinj hij)
    · intro i
      exact Fin.cases (by simpa using hE) (fun j => by simpa using hmem j) i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun hj => ?_) (fun j' hj => ?_) j
        · simp at hj
        · rw [Fin.cons_zero, Fin.cons_succ, hinter j' ((hPx j').mpr (by
            simp only [Fin.val_zero, Fin.val_succ] at hj
            omega)), card_singleton]
      · refine Fin.cases (fun hj => ?_) (fun j' hj => ?_) j
        · simp at hj
        · rw [Fin.cons_succ, Fin.cons_succ]
          apply hadj
          simp only [Fin.val_succ] at hj
          omega
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun hj => ?_) (fun j' hj => ?_) j
        · simp at hj
        · rw [Fin.cons_zero, Fin.cons_succ]
          apply hdisj
          simp only [Fin.val_zero, Fin.val_succ] at hj
          omega
      · refine Fin.cases (fun hj => ?_) (fun j' hj => ?_) j
        · simp at hj
        · rw [Fin.cons_succ, Fin.cons_succ]
          apply hfar
          simp only [Fin.val_succ] at hj
          omega

private theorem small_degree {s : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hs : s.Nonempty) (hk : 2 ≤ k) (hF : ∀ E ∈ F, E ⊆ s ∧ #E = k)
    (hfree : ¬ ContainsLinearPath F ℓ) :
    ∃ x ∈ s, #(incident F x) ≤ (k - 1) * (ℓ - 1) * (#s - 2).choose (k - 2) := by
  by_contra! hdeg
  obtain ⟨_, _, P, _, _, _, _, _, _, hinj, hmem, hadj, hfar⟩ :=
    grow_path hs hk hF hdeg ℓ le_rfl
  exact hfree ⟨P, hinj, hmem, hadj, hfar⟩

/-- Delete a vertex of small degree and use Pascal's identity on the two bounds. -/
private theorem family_bound (hk : 2 ≤ k) (s : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (hF : ∀ E ∈ F, E ⊆ s ∧ #E = k)
    (hfree : ¬ ContainsLinearPath F ℓ) :
    #F ≤ (k - 1) * (ℓ - 1) * (#s - 1).choose (k - 1) := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    by_cases hempty : F = ∅
    · simp [hempty]
    obtain ⟨E, hE⟩ := nonempty_iff_ne_empty.mpr hempty
    have hs : 2 ≤ #s := hk.trans (by simpa [(hF E hE).2] using card_le_card (hF E hE).1)
    have hns : s.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx, hdeg⟩ := small_degree hns hk hF hfree
    let G := F.filter (fun D => x ∉ D)
    have hGsub : G ⊆ F := filter_subset _ _
    have hG (D : Finset (Fin n)) (hD : D ∈ G) : D ⊆ s.erase x ∧ #D = k := by
      obtain ⟨hDF, hxD⟩ := mem_filter.mp hD
      obtain ⟨hDs, hDk⟩ := hF D hDF
      exact ⟨fun z hz => mem_erase.mpr ⟨fun h => hxD (h ▸ hz), hDs hz⟩, hDk⟩
    have hGfree : ¬ ContainsLinearPath G ℓ := by
      rintro ⟨P, hinj, hmem, hadj, hfar⟩
      exact hfree ⟨P, hinj, fun i => hGsub (hmem i), hadj, hfar⟩
    have hrest := ih (s.erase x) (erase_ssubset hx) G hG hGfree
    have hsplit : #F = #(incident F x) + #G := by
      exact (card_filter_add_card_filter_not (s := F) (fun D : Finset (Fin n) => x ∈ D)).symm
    have hsize : #(s.erase x) - 1 = #s - 2 := by
      rw [card_erase_of_mem hx]
      omega
    rw [hsize] at hrest
    have hpascal : (#s - 1).choose (k - 1) =
        (#s - 2).choose (k - 2) + (#s - 2).choose (k - 1) := by
      have h₁ : #s - 1 = (#s - 2) + 1 := by omega
      have h₂ : k - 1 = (k - 2) + 1 := by omega
      simpa only [← h₁, ← h₂] using Nat.choose_succ_succ' (#s - 2) (k - 2)
    rw [hsplit, hpascal, Nat.mul_add]
    exact Nat.add_le_add hdeg hrest

end LinearPathTuran.Exact

theorem solution (k ℓ : ℕ) (hk : 2 ≤ k) (_hℓ : 1 ≤ ℓ) (n : ℕ) :
    exLin n k ℓ ≤ (k - 1) * (ℓ - 1) * (n - 1).choose (k - 1) := by
  classical
  unfold exLin
  apply Finset.sup_le
  intro F hF
  obtain ⟨hsub, hfree⟩ := mem_filter.mp hF
  have h := LinearPathTuran.Exact.family_bound hk (univ : Finset (Fin n)) F
    (fun E hE => mem_powersetCard.mp (mem_powerset.mp hsub hE)) hfree
  simpa using h
