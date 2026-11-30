-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.gibbs_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:19:31.769128+00:00
-- url     : https://prove2.me/submissions/6e4e1be7-5222-42a4-8a05-e5aad64b3ca5

import Definitions.hex_1a.hex_a1.Def_SharpPauliEntanglement_Exact_PauliLib2
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SPE_GD
open SharpPauliEntanglement.Exact
theorem moebius {α M : Type} [DecidableEq α] [AddCommGroup M] [Module ℂ M] (V : Finset α) (f : Finset α → M) :
    ∑ U ∈ V.powerset, ∑ B ∈ U.powerset, ((-1 : ℂ) ^ (U.card - B.card)) • f B = f V := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp
  | insert a V ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have key : ∀ U ∈ V.powerset,
        ∑ B ∈ (insert a U).powerset, ((-1 : ℂ) ^ ((insert a U).card - B.card)) • f B =
          -(∑ B ∈ U.powerset, ((-1 : ℂ) ^ (U.card - B.card)) • f B) +
            ∑ B ∈ U.powerset, ((-1 : ℂ) ^ (U.card - B.card)) • f (insert a B) := by
      intro U hU
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.1 hU h)
      rw [Finset.sum_powerset_insert haU, Finset.card_insert_of_notMem haU]
      congr 1
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun B hB => ?_)
        have hle := Finset.card_le_card (Finset.mem_powerset.1 hB)
        rw [show U.card + 1 - B.card = (U.card - B.card) + 1 by omega, pow_succ]
        simp
      · refine Finset.sum_congr rfl (fun B hB => ?_)
        have haB : a ∉ B := fun h => haU (Finset.mem_powerset.1 hB h)
        rw [Finset.card_insert_of_notMem haB]
        congr 2
        omega
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      add_neg_cancel_left]
    exact ih (fun B => f (insert a B))
theorem sum_powerset_union {α M : Type} [DecidableEq α] [AddCommMonoid M] (s t : Finset α) (h : Disjoint s t)
    (φ : Finset α → M) :
    ∑ B ∈ (s ∪ t).powerset, φ B = ∑ B1 ∈ s.powerset, ∑ B2 ∈ t.powerset, φ (B1 ∪ B2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun B _ => (B ∩ s, B ∩ t)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro B hB
    simp only [Finset.mem_powerset] at hB
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hB]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨h1, h2⟩ := hp
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxs⟩
        · exact hx
        · exact absurd (h2 hx) (Finset.disjoint_left.1 h hxs)
      · intro hx; exact ⟨Or.inl hx, h1 hx⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxt⟩
        · exact absurd hxt (Finset.disjoint_left.1 h (h1 hx))
        · exact hx
      · intro hx; exact ⟨Or.inr hx, h2 hx⟩
  · intro B hB
    simp only [Finset.mem_powerset] at hB
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hB]
theorem mp_insert {Q V : Type} [Fintype Q] [DecidableEq V] (s : Finset V) (a : V) (ha : a ∉ s)
    (f : V → Op Q) (hc : ∀ x ∈ insert a s, ∀ y ∈ insert a s, Commute (f x) (f y)) :
    matrixProduct (insert a s) f = f a * matrixProduct s f := by
  unfold matrixProduct
  rw [((Finset.toList_insert ha).map f).prod_eq' ?_]
  · simp
  · refine List.pairwise_of_forall_mem_list ?_
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    exact hc x' (Finset.mem_toList.1 hx') y' (Finset.mem_toList.1 hy')
theorem mp_empty {Q V : Type} [Fintype Q] [DecidableEq V] (f : V → Op Q) :
    matrixProduct (∅ : Finset V) f = 1 := by
  simp [matrixProduct]
theorem mp_expand {Q V : Type} [Fintype Q] [DecidableEq V] (R : V → Op Q) (c : V → ℂ) :
    ∀ Γ : Finset V, (∀ x ∈ Γ, ∀ y ∈ Γ, Commute (R x) (R y)) →
      matrixProduct Γ (fun γ => R γ + c γ • (1 : Op Q)) =
        ∑ Γ1 ∈ Γ.powerset, (∏ γ ∈ Γ \ Γ1, c γ) • matrixProduct Γ1 R := by
  intro Γ
  induction Γ using Finset.induction_on with
  | empty => intro _; simp [mp_empty]
  | insert a s ha ih =>
    intro hc
    have hcs : ∀ x ∈ s, ∀ y ∈ s, Commute (R x) (R y) := fun x hx y hy =>
      hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hcD : ∀ x ∈ insert a s, ∀ y ∈ insert a s,
        Commute (R x + c x • (1 : Op Q)) (R y + c y • (1 : Op Q)) := by
      intro x hx y hy
      exact ((hc x hx y hy).add_right ((Commute.one_right _).smul_right _)).add_left
        (((Commute.one_left _).smul_left _).add_right
          (((Commute.one_left _).smul_left _).smul_right _))
    rw [mp_insert s a ha _ hcD, ih hcs, Finset.sum_powerset_insert ha]
    have e1 : ∀ Γ1 ∈ s.powerset, (∏ γ ∈ insert a s \ Γ1, c γ) • matrixProduct Γ1 R =
        c a • ((∏ γ ∈ s \ Γ1, c γ) • matrixProduct Γ1 R) := by
      intro Γ1 hΓ1
      have haΓ : a ∉ Γ1 := fun h => ha (Finset.mem_powerset.1 hΓ1 h)
      rw [Finset.insert_sdiff_of_notMem _ haΓ, Finset.prod_insert (by simp [ha]), smul_smul]
    have e2 : ∀ Γ1 ∈ s.powerset,
        (∏ γ ∈ insert a s \ insert a Γ1, c γ) • matrixProduct (insert a Γ1) R =
          R a * ((∏ γ ∈ s \ Γ1, c γ) • matrixProduct Γ1 R) := by
      intro Γ1 hΓ1
      have hsub := Finset.mem_powerset.1 hΓ1
      have haΓ : a ∉ Γ1 := fun h => ha (hsub h)
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha, mul_smul_comm,
        mp_insert Γ1 a haΓ R (fun x hx y hy => hc x (Finset.insert_subset_insert a hsub hx) y
          (Finset.insert_subset_insert a hsub hy))]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.smul_sum, ← Finset.mul_sum,
      add_mul, smul_mul_assoc, one_mul, add_comm]
section Graph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
theorem conn_sub {C C' U : Finset V} (hC : ConnectedSet G C) (hCU : C ⊆ U) {x : V}
    (hx : x ∈ C) (hx' : x ∈ C') (hcl : ∀ i ∈ C', ∀ j ∈ U, G.Adj i j → j ∈ C') : C ⊆ C' := by
  intro y hy
  obtain ⟨w⟩ := hC.2 ⟨x, hx⟩ ⟨y, hy⟩
  suffices H : ∀ (a b : (C : Set V)), (G.induce (C : Set V)).Walk a b →
      (a : V) ∈ C' → (b : V) ∈ C' from H _ _ w hx'
  intro a b w
  induction w with
  | nil => exact id
  | cons hadj _ ih =>
    intro ha
    apply ih
    refine hcl _ ha _ (hCU (Finset.mem_coe.1 (Subtype.prop _))) ?_
    simpa using hadj
theorem conn_singleton (x : V) : ConnectedSet G {x} := by
  refine ⟨Finset.singleton_nonempty x, fun u v => ?_⟩
  have : u = v := by
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    subst hu; subst hv; rfl
  subst this
  exact SimpleGraph.Reachable.refl _
theorem conn_insert {C : Finset V} (hC : ConnectedSet G C) {i j : V} (hi : i ∈ C)
    (hij : G.Adj i j) : ConnectedSet G (insert j C) := by
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  have hsub : (C : Set V) ≤ ((insert j C : Finset V) : Set V) := by
    intro z hz
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz ⊢
    exact Or.inr hz
  have hi' : i ∈ ((insert j C : Finset V) : Set V) := hsub hi
  have key : ∀ v : ((insert j C : Finset V) : Set V),
      (G.induce ((insert j C : Finset V) : Set V)).Reachable ⟨i, hi'⟩ v := by
    rintro ⟨v, hv⟩
    have hv' : v = j ∨ v ∈ C := by simpa using hv
    rcases hv' with rfl | hvC
    · exact SimpleGraph.Adj.reachable (by simpa using hij)
    · have := (hC.2 ⟨i, hi⟩ ⟨v, hvC⟩).map (G.induceHomOfLE hsub).toHom
      exact this
  intro u v
  exact (key u).symm.trans (key v)
theorem mem_PF (S : Finset V) (Γ : Finset (Finset V)) :
    Γ ∈ polymerFamilies G S ↔ (∀ γ ∈ Γ, γ ⊆ S ∧ ConnectedSet G γ) ∧
      ∀ C ∈ Γ, ∀ D ∈ Γ, C ≠ D → compatible G C D := by
  unfold polymerFamilies
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun γ hγ => ?_, h2⟩
    have := h1 hγ
    simp only [Finset.mem_filter, Finset.mem_powerset] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun γ hγ => ?_, h2⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact h1 γ hγ
theorem PF_closed {Γ : Finset (Finset V)} (hΓ : ∀ C ∈ Γ, ∀ D ∈ Γ, C ≠ D → compatible G C D)
    {γ : Finset V} (hγ : γ ∈ Γ) : ∀ i ∈ γ, ∀ j ∈ Γ.biUnion id, G.Adj i j → j ∈ γ := by
  intro i hi j hj hadj
  obtain ⟨δ, hδ, hjδ⟩ := Finset.mem_biUnion.1 hj
  by_cases h : γ = δ
  · subst h; exact hjδ
  · exact absurd hadj ((hΓ γ hγ δ hδ h).2 i hi j hjδ)
theorem PF_sub {Γ Γ' : Finset (Finset V)} (hc : ∀ γ ∈ Γ, ConnectedSet G γ)
    (hc' : ∀ γ ∈ Γ', ConnectedSet G γ)
    (hp : ∀ C ∈ Γ, ∀ D ∈ Γ, C ≠ D → compatible G C D)
    (hp' : ∀ C ∈ Γ', ∀ D ∈ Γ', C ≠ D → compatible G C D)
    (hU : Γ.biUnion id = Γ'.biUnion id) : Γ ⊆ Γ' := by
  intro γ hγ
  obtain ⟨x, hx⟩ := (hc γ hγ).1
  have hxU : x ∈ Γ'.biUnion id := by rw [← hU]; exact Finset.mem_biUnion.2 ⟨γ, hγ, hx⟩
  obtain ⟨δ, hδ, hxδ⟩ := Finset.mem_biUnion.1 hxU
  have hγU : γ ⊆ Γ.biUnion id := fun z hz => Finset.mem_biUnion.2 ⟨γ, hγ, hz⟩
  have hδU : δ ⊆ Γ.biUnion id := by
    rw [hU]; exact fun z hz => Finset.mem_biUnion.2 ⟨δ, hδ, hz⟩
  have h1 : γ ⊆ δ := conn_sub G (hc γ hγ) hγU hx hxδ (fun i hi j hj ha =>
    PF_closed G hp' hδ i hi j (by rw [← hU]; exact hj) ha)
  have h2 : δ ⊆ γ := conn_sub G (hc' δ hδ) hδU hxδ hx (PF_closed G hp hγ)
  rwa [Finset.Subset.antisymm h1 h2]
theorem PF_exists (U : Finset V) : ∃ Γ : Finset (Finset V),
    (∀ γ ∈ Γ, γ ⊆ U ∧ ConnectedSet G γ) ∧ (∀ C ∈ Γ, ∀ D ∈ Γ, C ≠ D → compatible G C D) ∧
      Γ.biUnion id = U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, by simp, by simp, by simp⟩
  · obtain ⟨C, hC𝒞, hmax⟩ := Finset.exists_max_image
      (U.powerset.filter (fun C => x ∈ C ∧ ConnectedSet G C)) Finset.card
      ⟨{x}, by simp [hx, conn_singleton]⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC𝒞
    obtain ⟨hCU, hxC, hCc⟩ := hC𝒞
    have hcl : ∀ i ∈ C, ∀ j ∈ U, G.Adj i j → j ∈ C := by
      intro i hi j hj hadj
      by_contra hjC
      have := hmax (insert j C) (by
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hj hCU, Finset.mem_insert_of_mem hxC,
          conn_insert G hCc hi hadj⟩)
      rw [Finset.card_insert_of_notMem hjC] at this
      omega
    obtain ⟨Γ', h1, h2, h3⟩ := ih (U \ C) (Finset.sdiff_ssubset hCU ⟨x, hxC⟩)
    refine ⟨insert C Γ', ?_, ?_, ?_⟩
    · intro γ hγ
      rcases Finset.mem_insert.1 hγ with rfl | hγ'
      · exact ⟨hCU, hCc⟩
      · exact ⟨(h1 γ hγ').1.trans Finset.sdiff_subset, (h1 γ hγ').2⟩
    · have hCcomp : ∀ D ∈ Γ', compatible G C D ∧ compatible G D C := by
        intro D hD
        have hDU := (h1 D hD).1
        have hdisj : Disjoint C D := Finset.disjoint_of_subset_right hDU Finset.disjoint_sdiff
        refine ⟨⟨hdisj, fun i hi j hj ha => ?_⟩, ⟨hdisj.symm, fun i hi j hj ha => ?_⟩⟩
        · exact Finset.disjoint_left.1 hdisj (hcl i hi j (Finset.sdiff_subset (hDU hj)) ha) hj
        · exact Finset.disjoint_left.1 hdisj (hcl j hj i (Finset.sdiff_subset (hDU hi)) ha.symm) hi
      intro A hA B hB hAB
      rcases Finset.mem_insert.1 hA with rfl | hA' <;> rcases Finset.mem_insert.1 hB with rfl | hB'
      · exact absurd rfl hAB
      · exact (hCcomp B hB').1
      · exact (hCcomp A hA').2
      · exact h2 A hA' B hB' hAB
    · rw [Finset.biUnion_insert, h3]
      simp [Finset.union_sdiff_of_subset hCU]
end Graph
section Ham
variable {Q : Type} [Fintype Q] {m : ℕ} (H : PauliHamiltonian Q (Fin m)) (β : ℝ)
theorem F_union (B1 B2 : Finset (Fin m)) (hd : Disjoint B1 B2)
    (hc : ∀ i ∈ B1, ∀ j ∈ B2, Commute (pauliOp (H.term i)) (pauliOp (H.term j))) :
    normalizedExp H β (B1 ∪ B2) = normalizedExp H β B1 * normalizedExp H β B2 := by
  unfold normalizedExp
  have hcomm : Commute (∑ i ∈ B1, (-β * H.coeff i : ℂ) • pauliOp (H.term i))
      (∑ i ∈ B2, (-β * H.coeff i : ℂ) • pauliOp (H.term i)) :=
    Commute.sum_left _ _ _ (fun i hi => Commute.sum_right _ _ _ (fun j hj =>
      ((hc i hi j hj).smul_left _).smul_right _))
  rw [Finset.prod_union hd, Finset.sum_union hd, Matrix.exp_add_of_commute _ _ hcomm, mul_inv,
    smul_mul_smul_comm]
theorem D_union (U1 U2 : Finset (Fin m)) (hd : Disjoint U1 U2)
    (hc : ∀ i ∈ U1, ∀ j ∈ U2, Commute (pauliOp (H.term i)) (pauliOp (H.term j))) :
    inclusionExclusion H β (U1 ∪ U2) = inclusionExclusion H β U1 * inclusionExclusion H β U2 := by
  unfold inclusionExclusion
  rw [sum_powerset_union U1 U2 hd, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun B1 hB1 => Finset.sum_congr rfl (fun B2 hB2 => ?_))
  have h1 := Finset.mem_powerset.1 hB1
  have h2 := Finset.mem_powerset.1 hB2
  have hdB : Disjoint B1 B2 :=
    Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2 hd)
  rw [F_union H β B1 B2 hdB (fun i hi j hj => hc i (h1 hi) j (h2 hj)), smul_mul_smul_comm,
    ← pow_add, Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hdB]
  congr 2
  have := Finset.card_le_card h1
  have := Finset.card_le_card h2
  omega
theorem commute_of_compat {C D : Finset (Fin m)} (h : compatible (overlapGraph H) C D) :
    ∀ i ∈ C, ∀ j ∈ D, Commute (pauliOp (H.term i)) (pauliOp (H.term j)) := by
  intro i hi j hj
  apply pauliOp_commute_of_disjoint
  by_contra hnd
  have hij : i ≠ j := fun hij => Finset.disjoint_left.1 h.1 hi (hij ▸ hj)
  exact h.2 i hi j hj ⟨hij, hnd⟩
theorem compat_symm {V : Type} {G : SimpleGraph V} {C D : Finset V} (h : compatible G C D) :
    compatible G D C :=
  ⟨h.1.symm, fun i hi j hj ha => h.2 j hj i hi ha.symm⟩
theorem D_comm {C D : Finset (Fin m)} (h : compatible (overlapGraph H) C D) :
    Commute (inclusionExclusion H β C) (inclusionExclusion H β D) := by
  have h1 := D_union H β C D h.1 (commute_of_compat H h)
  have h2 := D_union H β D C h.1.symm (commute_of_compat H (compat_symm h))
  rw [Finset.union_comm] at h2
  exact h1.symm.trans h2
theorem D_empty : inclusionExclusion H β ∅ = 1 := by
  simp [inclusionExclusion, normalizedExp]
theorem D_biUnion : ∀ Γ : Finset (Finset (Fin m)),
    (∀ C ∈ Γ, ∀ D ∈ Γ, C ≠ D → compatible (overlapGraph H) C D) →
    inclusionExclusion H β (Γ.biUnion id) = matrixProduct Γ (inclusionExclusion H β) := by
  intro Γ
  induction Γ using Finset.induction_on with
  | empty => intro _; rw [mp_empty]; simp [D_empty]
  | insert a s ha ih =>
    intro hΓ
    have hs : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → compatible (overlapGraph H) C D :=
      fun C hC D hD => hΓ C (Finset.mem_insert_of_mem hC) D (Finset.mem_insert_of_mem hD)
    have hne : ∀ C ∈ s, a ≠ C := fun C hC h => ha (h ▸ hC)
    have hcomm : ∀ x ∈ insert a s, ∀ y ∈ insert a s,
        Commute (inclusionExclusion H β x) (inclusionExclusion H β y) := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; exact Commute.refl _
      · exact D_comm H β (hΓ x hx y hy hxy)
    rw [Finset.biUnion_insert, mp_insert s a ha _ hcomm, ← ih hs]
    apply D_union
    · exact (Finset.disjoint_biUnion_right _ _ _).2 (fun C hC =>
        (hΓ a (Finset.mem_insert_self a s) C (Finset.mem_insert_of_mem hC) (hne C hC)).1)
    · intro i hi j hj
      obtain ⟨C, hC, hjC⟩ := Finset.mem_biUnion.1 hj
      exact commute_of_compat H (hΓ a (Finset.mem_insert_self a s) C
        (Finset.mem_insert_of_mem hC) (hne C hC)) i hi j hjC
end Ham
section Split
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
theorem mem_cn (U : Finset V) (j : V) :
    j ∈ closedNeighborhood G U ↔ ∃ i ∈ U, j = i ∨ G.Adj i j := by
  simp [closedNeighborhood]
theorem PF_disj (Γ1 Γ2 : Finset (Finset V))
    (h2 : Γ2 ∈ polymerFamilies G (Finset.univ \ closedNeighborhood G (Γ1.biUnion id))) :
    Disjoint Γ1 Γ2 := by
  rw [Finset.disjoint_left]
  intro γ h1 hγ2
  rw [mem_PF] at h2
  obtain ⟨x, hx⟩ := (h2.1 γ hγ2).2.1
  have := (h2.1 γ hγ2).1 hx
  rw [Finset.mem_sdiff, mem_cn] at this
  exact this.2 ⟨x, Finset.mem_biUnion.2 ⟨γ, h1, hx⟩, Or.inl rfl⟩
theorem split_iff (Γ Γ1 : Finset (Finset V)) :
    (Γ ∈ polymerFamilies G Finset.univ ∧ Γ1 ∈ Γ.powerset) ↔
      (Γ ∈ (polymerFamilies G (Finset.univ \ closedNeighborhood G (Γ1.biUnion id))).image
          (fun Γ2 => Γ1 ∪ Γ2) ∧ Γ1 ∈ polymerFamilies G Finset.univ) := by
  constructor
  · rintro ⟨hΓ, hsub⟩
    rw [mem_PF] at hΓ
    obtain ⟨hm, hp⟩ := hΓ
    have hsub' := Finset.mem_powerset.1 hsub
    refine ⟨Finset.mem_image.2 ⟨Γ \ Γ1, ?_, Finset.union_sdiff_of_subset hsub'⟩, ?_⟩
    · rw [mem_PF]
      refine ⟨fun γ hγ => ?_, fun C hC D hD hCD =>
        hp C (Finset.sdiff_subset hC) D (Finset.sdiff_subset hD) hCD⟩
      rw [Finset.mem_sdiff] at hγ
      refine ⟨fun j hj => ?_, (hm γ hγ.1).2⟩
      rw [Finset.mem_sdiff, mem_cn]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨i, hi, hor⟩
      obtain ⟨δ, hδ, hiδ⟩ := Finset.mem_biUnion.1 hi
      have hne : δ ≠ γ := fun h => hγ.2 (h ▸ hδ)
      have hc := hp δ (hsub' hδ) γ hγ.1 hne
      rcases hor with rfl | ha
      · exact Finset.disjoint_left.1 hc.1 hiδ hj
      · exact hc.2 i hiδ j hj ha
    · rw [mem_PF]
      exact ⟨fun γ hγ => hm γ (hsub' hγ), fun C hC D hD => hp C (hsub' hC) D (hsub' hD)⟩
  · rintro ⟨hΓ, h1⟩
    obtain ⟨Γ2, h2, rfl⟩ := Finset.mem_image.1 hΓ
    refine ⟨?_, Finset.mem_powerset.2 Finset.subset_union_left⟩
    rw [mem_PF] at h1 h2 ⊢
    have cross : ∀ C ∈ Γ1, ∀ D ∈ Γ2, compatible G C D := by
      intro C hC D hD
      have hDsub := (h2.1 D hD).1
      have notN : ∀ j ∈ D, ∀ i ∈ C, ¬ (j = i ∨ G.Adj i j) := by
        intro j hj i hi hor
        have := hDsub hj
        rw [Finset.mem_sdiff, mem_cn] at this
        exact this.2 ⟨i, Finset.mem_biUnion.2 ⟨C, hC, hi⟩, hor⟩
      exact ⟨Finset.disjoint_left.2 (fun x hxC hxD => notN x hxD x hxC (Or.inl rfl)),
        fun i hi j hj ha => notN j hj i hi (Or.inr ha)⟩
    refine ⟨fun γ hγ => ?_, fun C hC D hD hCD => ?_⟩
    · rcases Finset.mem_union.1 hγ with h | h
      · exact h1.1 γ h
      · exact ⟨Finset.subset_univ _, (h2.1 γ h).2⟩
    · rcases Finset.mem_union.1 hC with hC' | hC' <;>
        rcases Finset.mem_union.1 hD with hD' | hD'
      · exact h1.2 C hC' D hD' hCD
      · exact cross C hC' D hD'
      · exact compat_symm (cross D hD' C hC')
      · exact h2.2 C hC' D hD' hCD
end Split
section Part2
variable {Q : Type} [Fintype Q] {m : ℕ} (H : PauliHamiltonian Q (Fin m)) (β : ℝ)
theorem D_eq_shift (r : Finset (Fin m) → ℝ) (γ : Finset (Fin m)) :
    inclusionExclusion H β γ = shiftedPolymer H β r γ + (-(r γ : ℂ)) • (1 : Op Q) := by
  rw [shiftedPolymer, neg_smul]
  abel
theorem R_comm (r : Finset (Fin m) → ℝ) {C D : Finset (Fin m)}
    (h : compatible (overlapGraph H) C D) :
    Commute (shiftedPolymer H β r C) (shiftedPolymer H β r D) := by
  unfold shiftedPolymer
  refine Commute.add_left ((Commute.one_left _).smul_left _) ?_
  exact Commute.add_right ((Commute.one_right _).smul_right _) (D_comm H β h)
theorem part2 (r : Finset (Fin m) → ℝ) :
    normalizedExp H β Finset.univ = polymerDecomposition H β r := by
  have step1 : normalizedExp H β Finset.univ =
      ∑ U ∈ (Finset.univ : Finset (Fin m)).powerset, inclusionExclusion H β U := by
    unfold inclusionExclusion
    exact (moebius _ _).symm
  have step2 : ∑ U ∈ (Finset.univ : Finset (Fin m)).powerset, inclusionExclusion H β U =
      ∑ Γ ∈ polymerFamilies (overlapGraph H) Finset.univ,
        matrixProduct Γ (inclusionExclusion H β) := by
    symm
    refine Finset.sum_bij (fun Γ _ => Γ.biUnion id)
      (fun Γ _ => Finset.mem_powerset.2 (Finset.subset_univ _)) ?_ ?_ ?_
    · intro Γ hΓ Γ' hΓ' heq
      rw [mem_PF] at hΓ hΓ'
      exact Finset.Subset.antisymm
        (PF_sub _ (fun γ h => (hΓ.1 γ h).2) (fun γ h => (hΓ'.1 γ h).2) hΓ.2 hΓ'.2 heq)
        (PF_sub _ (fun γ h => (hΓ'.1 γ h).2) (fun γ h => (hΓ.1 γ h).2) hΓ'.2 hΓ.2 heq.symm)
    · intro U _
      obtain ⟨Γ, h1, h2, h3⟩ := PF_exists (overlapGraph H) U
      exact ⟨Γ, (mem_PF _ _ _).2 ⟨fun γ h => ⟨Finset.subset_univ _, (h1 γ h).2⟩, h2⟩, h3⟩
    · intro Γ hΓ
      exact (D_biUnion H β Γ ((mem_PF _ _ _).1 hΓ).2).symm
  have step3 : ∀ Γ ∈ polymerFamilies (overlapGraph H) Finset.univ,
      matrixProduct Γ (inclusionExclusion H β) =
        ∑ Γ1 ∈ Γ.powerset, (∏ γ ∈ Γ \ Γ1, (-(r γ : ℂ))) •
          matrixProduct Γ1 (shiftedPolymer H β r) := by
    intro Γ hΓ
    have hp := ((mem_PF _ _ _).1 hΓ).2
    have : matrixProduct Γ (inclusionExclusion H β) =
        matrixProduct Γ (fun γ => shiftedPolymer H β r γ + (-(r γ : ℂ)) • (1 : Op Q)) := by
      congr 1
      funext γ
      exact D_eq_shift H β r γ
    rw [this, mp_expand _ _ Γ]
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; exact Commute.refl _
    · exact R_comm H β r (hp x hx y hy hxy)
  rw [step1, step2, Finset.sum_congr rfl step3, Finset.sum_comm' (split_iff _)]
  unfold polymerDecomposition
  refine Finset.sum_congr rfl (fun Γ1 hΓ1 => ?_)
  rw [Finset.sum_image, ← Finset.sum_smul]
  · congr 1
    unfold polymerPolynomial
    push_cast
    refine Finset.sum_congr rfl (fun Γ2 h2 => ?_)
    rw [Finset.union_sdiff_cancel_left (PF_disj _ Γ1 Γ2 h2)]
  · intro Γ2 h2 Γ2' h2' heq
    have e1 := Finset.union_sdiff_cancel_left (PF_disj _ Γ1 Γ2 h2)
    have e2 := Finset.union_sdiff_cancel_left (PF_disj _ Γ1 Γ2' h2')
    simp only at heq
    rw [← e1, ← e2, heq]
theorem part1 :
    ((∏ i, (Real.cosh (termZ H β i) : ℂ))⁻¹) • NormedSpace.exp ((-β : ℂ) • hamiltonian H) =
      normalizedExp H β Finset.univ := by
  unfold normalizedExp hamiltonian
  rw [Finset.smul_sum]
  simp only [smul_smul]
end Part2
section Sep
variable {Q : Type} [Fintype Q]
def prodOf (L : List (PauliWord Q × Bool)) : Op Q :=
  (L.map (fun a => (1 : Op Q) + (if a.2 then (-1 : ℂ) else 1) • pauliOp a.1)).prod
theorem prodOf_append (L L' : List (PauliWord Q × Bool)) :
    prodOf (L ++ L') = prodOf L * prodOf L' := by
  simp [prodOf, List.map_append, List.prod_append]
def DisjCone (S : Finset Q) (M : Op Q) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (L : ι → List (PauliWord Q × Bool)),
    (∀ i, 0 ≤ w i) ∧
    (∀ i, (L i).Pairwise (fun a b => Disjoint (pauliSupport a.1) (pauliSupport b.1))) ∧
    (∀ i, ∀ a ∈ L i, pauliSupport a.1 ⊆ S) ∧
    M = ∑ i, (w i : ℂ) • prodOf (L i)
theorem DisjCone.cone {S : Finset Q} {M : Op Q} (h : DisjCone S M) : PauliSeparableCone M := by
  obtain ⟨ι, _, w, L, hw, hp, -, rfl⟩ := h
  apply pauliSeparableCone_sum
  intro i _
  exact pauliSeparableCone_smul (pauliSeparableCone_prod_disjoint (L i) (hp i)) (hw i)
theorem disjCone_one (S : Finset Q) : DisjCone S (1 : Op Q) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => [], by simp, by simp, by simp, by simp [prodOf]⟩
theorem DisjCone.mul {S T : Finset Q} (hST : Disjoint S T) {M N : Op Q} (hM : DisjCone S M)
    (hN : DisjCone T N) : DisjCone (S ∪ T) (M * N) := by
  obtain ⟨ι, _, w, L, hw, hp, hs, rfl⟩ := hM
  obtain ⟨κ, _, w', L', hw', hp', hs', rfl⟩ := hN
  refine ⟨ι × κ, inferInstance, fun p => w p.1 * w' p.2, fun p => L p.1 ++ L' p.2,
    fun p => mul_nonneg (hw _) (hw' _), ?_, ?_, ?_⟩
  · intro p
    rw [List.pairwise_append]
    exact ⟨hp _, hp' _, fun a ha b hb => Finset.disjoint_of_subset_left (hs _ a ha)
      (Finset.disjoint_of_subset_right (hs' _ b hb) hST)⟩
  · intro p a ha
    rcases List.mem_append.1 ha with h | h
    · exact (hs _ a h).trans Finset.subset_union_left
    · exact (hs' _ a h).trans Finset.subset_union_right
  · rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [smul_mul_smul_comm, prodOf_append]
    push_cast
    rfl
theorem herm_sum {ι : Type} (s : Finset ι) (f : ι → Op Q) (h : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi)
theorem herm_real_smul (a : ℝ) {M : Op Q} (hM : M.IsHermitian) : ((a : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hM]
  simp
end Sep
section Part3
variable {Q : Type} [Fintype Q] {m : ℕ} (H : PauliHamiltonian Q (Fin m)) (β : ℝ)
def Sγ (γ : Finset (Fin m)) : Finset Q := γ.biUnion (fun i => pauliSupport (H.term i))
theorem D_suppIn (γ : Finset (Fin m)) : SuppIn (Sγ H γ) (inclusionExclusion H β γ) := by
  unfold inclusionExclusion
  refine suppIn_sum _ _ (fun B hB => suppIn_smul _ ?_)
  unfold normalizedExp
  refine suppIn_smul _ (suppIn_exp (suppIn_sum _ _ (fun i hi => suppIn_smul _ ?_)))
  refine suppIn_pauliOp (fun q hq => ?_)
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_powerset.1 hB hi, hq⟩
theorem D_herm (γ : Finset (Fin m)) : (inclusionExclusion H β γ).IsHermitian := by
  unfold inclusionExclusion normalizedExp
  refine herm_sum _ _ (fun B _ => ?_)
  have e1 : ((-1 : ℂ) ^ (γ.card - B.card)) = (((-1 : ℝ) ^ (γ.card - B.card) : ℝ) : ℂ) := by
    push_cast; rfl
  have e2 : ((∏ i ∈ B, (Real.cosh (termZ H β i) : ℂ))⁻¹) =
      (((∏ i ∈ B, Real.cosh (termZ H β i))⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e1, e2]
  refine herm_real_smul _ (herm_real_smul _ (Matrix.IsHermitian.exp (herm_sum _ _ (fun i _ => ?_))))
  have e3 : (-β * H.coeff i : ℂ) = ((-β * H.coeff i : ℝ) : ℂ) := by push_cast; rfl
  rw [e3]
  exact herm_real_smul _ (pauliOp_isHermitian _)
theorem S_disj {C D : Finset (Fin m)} (h : compatible (overlapGraph H) C D) :
    Disjoint (Sγ H C) (Sγ H D) := by
  unfold Sγ
  rw [Finset.disjoint_biUnion_left]
  intro i hi
  rw [Finset.disjoint_biUnion_right]
  intro j hj
  by_contra hnd
  have hij : i ≠ j := fun hij => Finset.disjoint_left.1 h.1 hi (hij ▸ hj)
  exact h.2 i hi j hj ⟨hij, hnd⟩
theorem R_disjCone (r : Finset (Fin m) → ℝ) (γ : Finset (Fin m))
    (hγ : pauliNorm (inclusionExclusion H β γ) ≤ r γ) :
    DisjCone (Sγ H γ) (shiftedPolymer H β r γ) := by
  obtain ⟨k, w, P, s, hw, hS, heq⟩ := shift_decomposition (inclusionExclusion H β γ)
    (D_herm H β γ) (D_suppIn H β γ) (r γ) hγ
  refine ⟨Fin k, inferInstance, w, fun i => [(P i, s i)], hw, by simp, ?_, ?_⟩
  · intro i a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact hS i
  · unfold shiftedPolymer
    rw [heq]
    simp [prodOf]
theorem mp_disjCone (r : Finset (Fin m) → ℝ)
    (hr : ∀ γ : Finset (Fin m), ConnectedSet (overlapGraph H) γ →
      pauliNorm (inclusionExclusion H β γ) ≤ r γ) :
    ∀ l : List (Finset (Fin m)), l.Pairwise (compatible (overlapGraph H)) →
      (∀ γ ∈ l, ConnectedSet (overlapGraph H) γ) →
      DisjCone (l.toFinset.biUnion (Sγ H)) ((l.map (shiftedPolymer H β r)).prod)
  | [] => fun _ _ => by simpa using disjCone_one (∅ : Finset Q)
  | γ :: l => fun hp hc => by
      rw [List.pairwise_cons] at hp
      rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.biUnion_insert]
      apply DisjCone.mul
      · rw [Finset.disjoint_biUnion_right]
        intro δ hδ
        exact S_disj H (hp.1 δ (List.mem_toFinset.1 hδ))
      · exact R_disjCone H β r γ (hr γ (hc γ (by simp)))
      · exact mp_disjCone r hr l hp.2 (fun δ hδ => hc δ (by simp [hδ]))
theorem FV_cone (r : Finset (Fin m) → ℝ)
    (hr : ∀ γ : Finset (Fin m), ConnectedSet (overlapGraph H) γ →
      pauliNorm (inclusionExclusion H β γ) ≤ r γ)
    (hpos : ∀ S : Finset (Fin m), 0 ≤ polymerPolynomial (overlapGraph H) r S) :
    PauliSeparableCone (normalizedExp H β Finset.univ) := by
  rw [part2 H β r]
  unfold polymerDecomposition
  refine pauliSeparableCone_sum _ _ (fun Γ1 hΓ1 => pauliSeparableCone_smul ?_ (hpos _))
  have hp := ((mem_PF _ _ _).1 hΓ1)
  refine (mp_disjCone H β r hr Γ1.toList ?_ ?_).cone
  · refine List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList Γ1) (fun a ha b hb hab => ?_)
    exact hp.2 a (Finset.mem_toList.1 ha) b (Finset.mem_toList.1 hb) hab
  · intro γ hγ
    exact (hp.1 γ (Finset.mem_toList.1 hγ)).2
theorem part3 (r : Finset (Fin m) → ℝ)
    (hr : ∀ γ : Finset (Fin m), ConnectedSet (overlapGraph H) γ →
      pauliNorm (inclusionExclusion H β γ) ≤ r γ)
    (hpos : ∀ S : Finset (Fin m), 0 ≤ polymerPolynomial (overlapGraph H) r S) :
    PauliSeparable (gibbs (hamiltonian H) β) := by
  set E := NormedSpace.exp ((-β : ℂ) • hamiltonian H) with hEdef
  have h1 := part1 H β
  have hc : 0 < ∏ i, Real.cosh (termZ H β i) := Finset.prod_pos (fun i _ => Real.cosh_pos _)
  have hE : E = ((∏ i, Real.cosh (termZ H β i) : ℝ) : ℂ) • normalizedExp H β Finset.univ := by
    rw [← h1, smul_smul]
    push_cast
    rw [mul_inv_cancel₀, one_smul]
    exact_mod_cast hc.ne'
  have hEc : PauliSeparableCone E := by
    rw [hE]; exact pauliSeparableCone_smul (FV_cone H β r hr hpos) hc.le
  obtain ⟨k, w, a, s, hw, hEq⟩ := hEc
  have htr : E.trace = ((∑ i, w i : ℝ) : ℂ) := by
    rw [hEq, Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.trace_smul, trace_productPauliProjector, smul_eq_mul, mul_one]
  have hEne : E ≠ 0 := by
    have hinv : E * NormedSpace.exp (-((-β : ℂ) • hamiltonian H)) = 1 := by
      have hX : Commute ((-β : ℂ) • hamiltonian H) (-((-β : ℂ) • hamiltonian H)) :=
        (Commute.refl ((-β : ℂ) • hamiltonian H)).neg_right
      rw [hEdef, ← Matrix.exp_add_of_commute _ _ hX, add_neg_cancel, NormedSpace.exp_zero]
    intro h0
    rw [h0, zero_mul] at hinv
    exact zero_ne_one hinv
  have hW : 0 < ∑ i, w i := by
    rcases (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hw i)).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hEne
      rw [hEq]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => hw i)).1 h.symm
      exact Finset.sum_eq_zero (fun i hi => by rw [hz i hi]; simp)
  unfold gibbs
  refine ⟨k, fun i => w i / ∑ j, w j, a, s, fun i => div_nonneg (hw i) hW.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hW.ne']
  · show (E.trace)⁻¹ • E = _
    rw [htr]
    conv_lhs => rw [hEq]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul]
    push_cast
    rw [div_eq_inv_mul]
theorem gibbs_decomposition_gen (_hβ : 0 ≤ β) (r : Finset (Fin m) → ℝ)
    (hr : ∀ γ : Finset (Fin m), ConnectedSet (overlapGraph H) γ →
      pauliNorm (inclusionExclusion H β γ) ≤ r γ) :
    ((∏ i, (Real.cosh (termZ H β i) : ℂ))⁻¹) •
        NormedSpace.exp ((-β : ℂ) • hamiltonian H) =
      normalizedExp H β Finset.univ ∧
    normalizedExp H β Finset.univ = polymerDecomposition H β r ∧
    ((∀ S : Finset (Fin m), 0 ≤ polymerPolynomial (overlapGraph H) r S) →
      PauliSeparable (gibbs (hamiltonian H) β)) :=
  ⟨part1 H β, part2 H β r, part3 H β r hr⟩
end Part3
end SPE_GD
open SharpPauliEntanglement.Exact
theorem solution {n m : ℕ} (H : PauliHamiltonian (Fin n) (Fin m))
    (β : ℝ) (hβ : 0 ≤ β) (r : Finset (Fin m) → ℝ)
    (hr : ∀ γ : Finset (Fin m), ConnectedSet (overlapGraph H) γ →
      pauliNorm (inclusionExclusion H β γ) ≤ r γ) :
    ((∏ i, (Real.cosh (termZ H β i) : ℂ))⁻¹) •
        NormedSpace.exp ((-β : ℂ) • hamiltonian H) =
      normalizedExp H β Finset.univ ∧
    normalizedExp H β Finset.univ = polymerDecomposition H β r ∧
    ((∀ S : Finset (Fin m), 0 ≤ polymerPolynomial (overlapGraph H) r S) →
      PauliSeparable (gibbs (hamiltonian H) β)) := by
  convert SPE_GD.gibbs_decomposition_gen H β hβ r (by convert hr)
