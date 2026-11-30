-- Prove2me | solution 1 for MetricTSPSublinear.tour_heldKarp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:12:42.978166+00:00
-- url     : https://prove2.me/submissions/4fe00e13-10f5-468e-aa23-c9b4dc3d9a0b

import Definitions.hex_fa.hex_29.Def_MetricTSP_model

theorem solution {n : ℕ} (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (hsym : ∀ u v, d u v = d v u)
    (π : Equiv.Perm (Fin n)) :
    ∃ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x ∧
      (1 / 2) * ∑ u, ∑ v, d u v * x u v = MetricTSP.tourCost d π := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  set r := finRotate (m + 3) with hrdef
  have hcoe : ∀ j : Fin (m + 3), ((r j : Fin (m + 3)) : ℕ) = if (j : ℕ) = m + 2 then 0 else (j : ℕ) + 1 := by
    intro j
    exact (coe_finRotate (n := m + 2) j).trans (by simp [Fin.ext_iff])
  have hr1 : ∀ j, r j ≠ j := by
    intro j h
    have h1 := hcoe j
    rw [h] at h1
    split_ifs at h1 <;> omega
  have hr2 : ∀ j, r (r j) ≠ j := by
    intro j h
    have h1 := hcoe j
    have h2 := hcoe (r j)
    rw [h] at h2
    have hj := j.isLt
    split_ifs at h1 h2 <;> omega
  have hr3 : ∀ j, r j ≠ r.symm j := by
    intro j h
    apply hr2 j
    rw [h, Equiv.apply_symm_apply]
  -- adjacency along the tour
  let adj : Fin (m + 3) → Fin (m + 3) → Prop := fun u v =>
    ∃ i, (π i = u ∧ π (r i) = v) ∨ (π i = v ∧ π (r i) = u)
  have hadj : ∀ j u, adj (π j) u ↔ u = π (r j) ∨ u = π (r.symm j) := by
    intro j u
    constructor
    · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · left; rw [← h2, π.injective h1]
      · right; rw [← h1]
        have : r i = j := π.injective h2
        rw [← this, Equiv.symm_apply_apply]
    · rintro (rfl | rfl)
      · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨r.symm j, Or.inr ⟨rfl, by rw [Equiv.apply_symm_apply]⟩⟩
  let x : Fin (m + 3) → Fin (m + 3) → ℝ := fun u v => if adj u v then 1 else 0
  have hadj_symm : ∀ u v, adj u v ↔ adj v u := by
    intro u v
    constructor <;> rintro ⟨i, h | h⟩ <;> exact ⟨i, by tauto⟩
  have hne2 : ∀ j, π (r j) ≠ π (r.symm j) := fun j h => hr3 j (π.injective h)
  -- sums over neighbours
  have hnbr : ∀ (j : Fin (m + 3)) (g : Fin (m + 3) → ℝ),
      ∑ u, g u * x (π j) u = g (π (r j)) + g (π (r.symm j)) := by
    intro j g
    have : ∀ u, g u * x (π j) u = if u ∈ ({π (r j), π (r.symm j)} : Finset _) then g u else 0 := by
      intro u
      simp only [x, Finset.mem_insert, Finset.mem_singleton]
      by_cases h : adj (π j) u
      · rw [if_pos h, if_pos ((hadj j u).mp h), mul_one]
      · rw [if_neg h, if_neg (fun h' => h ((hadj j u).mpr h')), mul_zero]
    rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_pair (hne2 j)]
  refine ⟨x, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v; simp only [x]; rw [if_congr (hadj_symm u v) rfl rfl]
  · intro v
    simp only [x]
    rw [if_neg]
    rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact hr1 i (π.injective (h2.trans h1.symm))
  · intro u v; simp only [x]; split_ifs <;> norm_num
  · intro u v; simp only [x]; split_ifs <;> norm_num
  · intro v
    obtain ⟨j, rfl⟩ := π.surjective v
    have := hnbr j (fun _ => 1)
    simp only [one_mul] at this
    rw [this]; norm_num
  · intro S hSne hSU
    -- boundary indices
    set P : Fin (m + 3) → Prop := fun i => π i ∈ S with hP
    obtain ⟨a, ha⟩ := hSne
    obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
      by_contra h; push Not at h; exact hSU (Finset.eq_univ_of_forall h)
    have hk : 2 ≤ m + 3 := by omega
    have hcyc := isCycle_finRotate_of_le hk
    have hfix : ∀ y, r y ≠ y := hr1
    have hprop : ∀ (Q : Fin (m + 3) → Prop) (ia ib : Fin (m + 3)), Q ia → ¬ Q ib →
        ∃ i, Q i ∧ ¬ Q (r i) := by
      intro Q ia ib hQa hQb
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht⟩ := hcyc.exists_pow_eq (hfix ia) (hfix ib)
      have : ∀ t : ℕ, Q ((r ^ t) ia) := by
        intro t
        induction t with
        | zero => simpa using hQa
        | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcon _ ih
      exact hQb (ht ▸ this t)
    have hPa : P (π.symm a) := by simp [hP, ha]
    have hPb : ¬ P (π.symm b) := by simp [hP, hb]
    obtain ⟨i1, h1, h1'⟩ := hprop P _ _ hPa hPb
    obtain ⟨i2, h2, h2'⟩ := hprop (fun i => ¬ P i) _ _ hPb (by simpa using hPa)
    simp only [not_not] at h2'
    have hx1 : x (π i1) (π (r i1)) = 1 := by
      simp only [x]; rw [if_pos ⟨i1, Or.inl ⟨rfl, rfl⟩⟩]
    have hx2 : x (π (r i2)) (π i2) = 1 := by
      simp only [x]; rw [if_pos ⟨i2, Or.inr ⟨rfl, rfl⟩⟩]
    have hpairs : (π i1, π (r i1)) ≠ (π (r i2), π i2) := by
      intro h
      simp only [Prod.mk.injEq] at h
      have e1 : i1 = r i2 := π.injective h.1
      have e2 : r i1 = i2 := π.injective h.2
      apply hr2 i2
      rw [← e1, e2]
    have hxnn : ∀ u v, 0 ≤ x u v := fun u v => by simp only [x]; split_ifs <;> norm_num
    rw [← Finset.sum_product']
    have hmem1 : (π i1, π (r i1)) ∈ S ×ˢ Sᶜ := Finset.mem_product.mpr ⟨h1, by simpa using h1'⟩
    have hmem2 : (π (r i2), π i2) ∈ S ×ˢ Sᶜ := Finset.mem_product.mpr ⟨h2', by simpa using h2⟩
    calc (2 : ℝ) = ∑ p ∈ ({(π i1, π (r i1)), (π (r i2), π i2)} : Finset _), x p.1 p.2 := by
          rw [Finset.sum_pair hpairs, hx1, hx2]; norm_num
      _ ≤ ∑ p ∈ S ×ˢ Sᶜ, x p.1 p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hxnn _ _)
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact hmem1
          · exact hmem2
  · -- objective
    have h1 : ∑ u, ∑ v, d u v * x u v = ∑ j, ∑ v, d (π j) v * x (π j) v :=
      (Equiv.sum_comp π (fun u => ∑ v, d u v * x u v)).symm
    have h2 : ∀ j, ∑ v, d (π j) v * x (π j) v = d (π j) (π (r j)) + d (π j) (π (r.symm j)) :=
      fun j => hnbr j (d (π j))
    have h3 : ∑ j, d (π j) (π (r.symm j)) = ∑ j, d (π j) (π (r j)) := by
      rw [← Equiv.sum_comp r (fun j => d (π j) (π (r.symm j)))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Equiv.symm_apply_apply, hsym]
    rw [h1, Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib, h3]
    unfold MetricTSP.tourCost
    ring
