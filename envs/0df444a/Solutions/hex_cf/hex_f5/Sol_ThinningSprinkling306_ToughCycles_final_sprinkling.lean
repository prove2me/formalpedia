-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.final_sprinkling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:00:59.929502+00:00
-- url     : https://prove2.me/submissions/30f3cab5-63e0-4e21-b3b8-7ab383398dcc

import Theorems.hex_70.hex_75.Thm_ThinningSprinkling306_ToughCycles_Aux_sampleProbability_eq_sum
import Definitions.hex_5f.hex_31.Def_ThinningSprinkling306_ToughCycles_Sprinkling

open Classical

namespace C2Aux

noncomputable def Pr {n : ℕ} (q : ℝ) (E : Finset (Fin n) → Prop) : ℝ :=
  ∑ S ∈ Finset.univ.filter E, q ^ S.card * (1 - q) ^ (n - S.card)

lemma Pr_congr {n : ℕ} (q : ℝ) {E E' : Finset (Fin n) → Prop} (h : ∀ S, E S ↔ E' S) :
    Pr q E = Pr q E' := by
  have : E = E' := funext fun S => propext (h S)
  subst this; rfl

lemma Pr_split {n : ℕ} (q : ℝ) (E X : Finset (Fin n) → Prop) :
    Pr q E = Pr q (fun S => E S ∧ X S) + Pr q (fun S => E S ∧ ¬ X S) := by
  unfold Pr
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter E) X]
  simp only [Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext <;> simp

lemma Pr_true {n : ℕ} (q : ℝ) : Pr (n := n) q (fun _ => True) = 1 := by
  unfold Pr
  have := Finset.sum_pow_mul_eq_add_pow q (1 - q) (Finset.univ : Finset (Fin n))
  rw [Finset.powerset_univ] at this
  simp only [Finset.card_univ, Fintype.card_fin, add_sub_cancel, one_pow] at this
  simpa using this

lemma Pr_vertex {n : ℕ} (q : ℝ) (E : Finset (Fin n) → Prop) (v : Fin n)
    (hE : ∀ S, E S ↔ E (S.erase v)) :
    Pr q (fun S => E S ∧ v ∈ S) = q * Pr q E := by
  have key : Pr q (fun S => E S ∧ v ∈ S) * (1 - q) = q * Pr q (fun S => E S ∧ v ∉ S) := by
    unfold Pr
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_nbij' (fun S => S.erase v) (fun S => insert v S)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨(hE S).1 hS.1, Finset.notMem_erase v S⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      refine ⟨?_, Finset.mem_insert_self v S⟩
      rw [hE, Finset.erase_insert hS.2]; exact hS.1
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.insert_erase hS.2
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.erase_insert hS.2
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.card_erase_of_mem hS.2]
      have h1 : 1 ≤ S.card := Finset.card_pos.2 ⟨v, hS.2⟩
      have h2 : S.card ≤ n := by
        simpa using Finset.card_le_univ S
      obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      have h3 : n - m = (n - (m + 1)) + 1 := by omega
      rw [h3, pow_succ, pow_succ]
      ring
  have hs := Pr_split q E (fun S => v ∈ S)
  linear_combination key - q * hs

lemma Pr_block {n : ℕ} (q : ℝ) (I : Finset (Fin n)) :
    ∀ E : Finset (Fin n) → Prop, (∀ S, E S ↔ E (S \ I)) →
      Pr q (fun S => E S ∧ I ⊆ S) = q ^ I.card * Pr q E := by
  induction I using Finset.induction_on with
  | empty =>
    intro E _
    simp only [Finset.empty_subset, and_true, Finset.card_empty, pow_zero, one_mul]
  | insert a I ha IH =>
    intro E hE
    have hEI : ∀ T : Finset (Fin n), E T ↔ E (T \ I) := by
      intro T
      have e : (T \ I) \ (insert a I) = T \ (insert a I) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; tauto
      rw [hE T, hE (T \ I), e]
    have h1 : Pr q (fun S => E S ∧ insert a I ⊆ S) = Pr q (fun S => (E S ∧ I ⊆ S) ∧ a ∈ S) :=
      Pr_congr q (fun S => by rw [Finset.insert_subset_iff]; tauto)
    rw [h1, Pr_vertex q _ a, IH E hEI, Finset.card_insert_of_notMem ha, pow_succ]
    · ring
    · intro S
      have e1 : (S.erase a) \ insert a I = S \ insert a I := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have e2 : I ⊆ S ↔ I ⊆ S.erase a := by
        constructor
        · intro h x hx; exact Finset.mem_erase.2 ⟨fun h' => ha (h' ▸ hx), h hx⟩
        · intro h x hx; exact (Finset.mem_erase.1 (h hx)).2
      rw [hE S, hE (S.erase a), e1, e2]

lemma Pr_avoid {n : ℕ} {ι : Type*} (q : ℝ) (I : ι → Finset (Fin n)) (s : Finset ι)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) :
    Pr q (fun S => ∀ i ∈ s, ¬ I i ⊆ S) = ∏ i ∈ s, (1 - q ^ (I i).card) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty]
    exact Pr_true q
  | insert a s ha IH =>
    have hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hsp := Pr_split q (fun S => ∀ i ∈ s, ¬ I i ⊆ S) (fun S => I a ⊆ S)
    have hb := Pr_block q (I a) (fun S => ∀ i ∈ s, ¬ I i ⊆ S) (by
      intro S
      apply forall_congr'; intro i; apply forall_congr'; intro hi
      have hdis : Disjoint (I i) (I a) :=
        hd i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s)
          (fun h => ha (h ▸ hi))
      constructor
      · intro h h'; exact h (h'.trans Finset.sdiff_subset)
      · intro h h'
        apply h
        intro x hx
        exact Finset.mem_sdiff.2 ⟨h' hx, Finset.disjoint_left.1 hdis hx⟩)
    have h1 : Pr q (fun S => ∀ i ∈ insert a s, ¬ I i ⊆ S) =
        Pr q (fun S => (∀ i ∈ s, ¬ I i ⊆ S) ∧ ¬ I a ⊆ S) :=
      Pr_congr q (fun S => by
        simp only [Finset.mem_insert, forall_eq_or_imp]; tauto)
    rw [h1, Finset.prod_insert ha, ← IH hd']
    linarith

end C2Aux

open ThinningSprinkling306.ToughCycles

namespace C2Aux

lemma mem_comp {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {v u : Fin n} :
    u ∈ component G W v ↔ ∃ (hv : v ∈ W) (hu : u ∈ W),
      (G.induce (W : Set (Fin n))).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  unfold component
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hv, hu, h⟩; exact ⟨hu, hv, hu, h⟩

lemma comp_sub {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (v : Fin n) :
    component G W v ⊆ W := by
  intro x hx; obtain ⟨_, hx, _⟩ := mem_comp.1 hx; exact hx

lemma self_mem_comp {n : ℕ} (G : SimpleGraph (Fin n)) {W : Finset (Fin n)} {v : Fin n}
    (h : v ∈ W) : v ∈ component G W v := mem_comp.2 ⟨h, h, SimpleGraph.Reachable.refl _⟩

lemma comp_eq {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {v u : Fin n}
    (h : u ∈ component G W v) : component G W u = component G W v := by
  obtain ⟨hv, hu, hr⟩ := mem_comp.1 h
  ext x
  rw [mem_comp, mem_comp]
  constructor
  · rintro ⟨_, hx, h'⟩; exact ⟨hv, hx, hr.trans h'⟩
  · rintro ⟨_, hx, h'⟩; exact ⟨hu, hx, hr.symm.trans h'⟩

lemma comp_mono {n : ℕ} (G : SimpleGraph (Fin n)) {W W' : Finset (Fin n)} (h : W ⊆ W')
    (v : Fin n) : component G W v ⊆ component G W' v := by
  intro x hx
  obtain ⟨hv, hx', hr⟩ := mem_comp.1 hx
  have hle : (W : Set (Fin n)) ≤ (W' : Set (Fin n)) := by
    intro y hy; exact_mod_cast h hy
  exact mem_comp.2 ⟨h hv, h hx', hr.map (SimpleGraph.induceHomOfLE (G := G) hle).toHom⟩

lemma comps_disj {n : ℕ} {G : SimpleGraph (Fin n)} {W C C' : Finset (Fin n)} {x : Fin n}
    (hC : C ∈ components G W) (hC' : C' ∈ components G W) (hx : x ∈ C) (hx' : x ∈ C') :
    C = C' := by
  unfold components at hC hC'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hC
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hC'
  rw [← comp_eq hx, ← comp_eq hx']

lemma walk_reach {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∀ {u v : Fin n} (w : G.Walk u v), (∀ x ∈ w.support, x ∈ S) →
      ∃ (hu : u ∈ S) (hv : v ∈ S), (G.induce (S : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, h => ⟨h _ (by simp), h _ (by simp), SimpleGraph.Reachable.refl _⟩
  | _, _, .cons ha p, h => by
    obtain ⟨hw, hv, hr⟩ := walk_reach G S p (fun x hx => h x (by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx))
    have hu : _ ∈ S := h _ (SimpleGraph.Walk.start_mem_support _)
    refine ⟨hu, hv, ?_⟩
    have hadj : (G.induce (S : Set (Fin n))).Adj ⟨_, hu⟩ ⟨_, hw⟩ := by simpa using ha
    exact hadj.reachable.trans hr

lemma seeded_sub {n : ℕ} {G : SimpleGraph (Fin n)} {W A C : Finset (Fin n)}
    (h : C ∈ seededComponents G W A) : C ∈ components G W ∧ (C ∩ A).Nonempty := by
  unfold seededComponents at h
  exact Finset.mem_filter.1 h

lemma key_det {n k : ℕ} (G : SimpleGraph (Fin n)) (W A B : Finset (Fin n)) (hA : A ⊆ W)
    (hbad : k ≤ (seededComponents G (W ∪ B) A).card) :
    ∃ C : Fin k → Finset (Fin n), Function.Injective C ∧
      (∀ i, C i ∈ seededComponents G W A) ∧
      ∀ (P : Path G) (a b : Fin k), a ≠ b → P.first ∈ C a → P.last ∈ C b →
        P.interior ⊆ B → False := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hbad
  let D : Fin k → Finset (Fin n) := fun a => (s.equivFin.symm (Fin.cast hcard.symm a) : Finset (Fin n))
  have hDmem : ∀ a, D a ∈ seededComponents G (W ∪ B) A := fun a => hs (s.equivFin.symm _).2
  have hDinj : Function.Injective D := by
    intro a b h
    have h1 := s.equivFin.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ h1
  have hx : ∀ a, ∃ x, x ∈ D a ∩ A := fun a => (seeded_sub (hDmem a)).2
  choose x hxm using hx
  have hxD : ∀ a, x a ∈ D a := fun a => (Finset.mem_inter.1 (hxm a)).1
  have hxA : ∀ a, x a ∈ A := fun a => (Finset.mem_inter.1 (hxm a)).2
  have hDc : ∀ a, D a ∈ components G (W ∪ B) := fun a => (seeded_sub (hDmem a)).1
  have hDcomp : ∀ a, component G (W ∪ B) (x a) = D a := by
    intro a
    have h := hDc a
    unfold components at h
    obtain ⟨y, _, hy⟩ := Finset.mem_image.1 h
    have := hxD a
    rw [← hy] at this ⊢
    exact comp_eq this
  let C : Fin k → Finset (Fin n) := fun a => component G W (x a)
  have hCsub : ∀ a, C a ⊆ D a := by
    intro a
    rw [← hDcomp a]
    exact comp_mono G Finset.subset_union_left _
  have hCmem : ∀ a, C a ∈ seededComponents G W A := by
    intro a
    unfold seededComponents
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨x a, Finset.mem_inter.2 ⟨self_mem_comp G (hA (hxA a)), hxA a⟩⟩⟩
    unfold components
    exact Finset.mem_image.2 ⟨x a, hA (hxA a), rfl⟩
  refine ⟨C, ?_, hCmem, ?_⟩
  · intro a b h
    have h1 : x b ∈ D a := hCsub a (by
      show x b ∈ C a
      rw [show C a = C b from h]
      exact self_mem_comp G (hA (hxA b)))
    exact hDinj (comps_disj (hDc a) (hDc b) h1 (hxD b))
  · intro P a b hab ha hb hint
    have hsupp : ∀ y ∈ P.walk.support, y ∈ W ∪ B := by
      intro y hy
      by_cases h1 : y = P.first
      · subst h1; exact Finset.mem_union_left _ (comp_sub G W _ ha)
      by_cases h2 : y = P.last
      · subst h2; exact Finset.mem_union_left _ (comp_sub G W _ hb)
      apply Finset.mem_union_right
      apply hint
      unfold Path.interior Path.vertices
      exact Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, List.mem_toFinset.2 hy⟩⟩
    obtain ⟨hu, hv, hr⟩ := walk_reach G (W ∪ B) P.walk hsupp
    have hlast : P.last ∈ component G (W ∪ B) P.first := mem_comp.2 ⟨hu, hv, hr⟩
    have hfD : P.first ∈ component G (W ∪ B) (x a) := by rw [hDcomp a]; exact hCsub a ha
    rw [comp_eq hfD, hDcomp a] at hlast
    exact hab (hDinj (comps_disj (hDc a) (hDc b) hlast (hCsub b hb)))

end C2Aux

namespace C2Aux

lemma interior_card {n k : ℕ} {G : SimpleGraph (Fin n)} {W A : Finset (Fin n)}
    {C : Fin k → Finset (Fin n)} (hinj : Function.Injective C)
    (hmem : ∀ i, C i ∈ seededComponents G W A) (P : Path G) (hlen : P.walk.length ≤ 3)
    (hj : JoinsParts C P) : P.interior.card ≤ 2 := by
  obtain ⟨a, b, hab, ha, hb⟩ := hj
  have hne : P.first ≠ P.last := by
    intro he
    rw [he] at ha
    exact hab (hinj (comps_disj (seeded_sub (hmem a)).1 (seeded_sub (hmem b)).1 ha hb))
  have hV : P.vertices.card ≤ 4 := by
    unfold Path.vertices
    have := List.toFinset_card_le P.walk.support
    rw [SimpleGraph.Walk.length_support] at this
    omega
  have hf : P.first ∈ P.vertices := by
    unfold Path.vertices; exact List.mem_toFinset.2 P.walk.start_mem_support
  have hl : P.last ∈ P.vertices.erase P.first :=
    Finset.mem_erase.2 ⟨hne.symm, by unfold Path.vertices; exact List.mem_toFinset.2 P.walk.end_mem_support⟩
  unfold Path.interior
  rw [Finset.card_erase_of_mem hl, Finset.card_erase_of_mem hf]
  omega

lemma interior_sub {n : ℕ} {G : SimpleGraph (Fin n)} (P : Path G) : P.interior ⊆ P.vertices := by
  intro x hx
  unfold Path.interior at hx
  exact (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2

lemma core {n k : ℕ} (G : SimpleGraph (Fin n)) (W A : Finset (Fin n)) (hA : A ⊆ W) (t q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hWJ : WellJoined G W A k t) :
    Pr q (fun B => k ≤ (seededComponents G (W ∪ B) A).card) ≤
      (n : ℝ) ^ k * Real.exp (-((k : ℝ) * t / 4) * q ^ 2) := by
  have hWJ' : ∀ C : Fin k → Finset (Fin n), ∃ r : ℕ, ∃ P : Fin r → Path G,
      (Function.Injective C ∧ ∀ i, C i ∈ seededComponents G W A) →
      ((k : ℝ) * t / 4 ≤ (r : ℝ) ∧
      (∀ i, (P i).walk.length ≤ 3 ∧ JoinsParts C (P i) ∧
        Disjoint (P i).interior (unionParts C)) ∧
      DisjointOutside (unionParts C) P) := by
    intro C
    by_cases h : Function.Injective C ∧ ∀ i, C i ∈ seededComponents G W A
    · obtain ⟨r, P, h1⟩ := hWJ C h.1 h.2
      exact ⟨r, P, fun _ => h1⟩
    · exact ⟨0, Fin.elim0, fun h' => absurd h' h⟩
  choose r P hP using hWJ'
  let T := (Fintype.piFinset (fun _ : Fin k => seededComponents G W A)).filter
    (fun C => Function.Injective C)
  let F : (Fin k → Finset (Fin n)) → Finset (Fin n) → Prop :=
    fun C S => ∀ i ∈ (Finset.univ : Finset (Fin (r C))), ¬ (P C i).interior ⊆ S
  have hw : ∀ S : Finset (Fin n), 0 ≤ q ^ S.card * (1 - q) ^ (n - S.card) := fun S => by
    have : 0 ≤ 1 - q := by linarith
    positivity
  have hif : ∀ (C : Fin k → Finset (Fin n)) (S : Finset (Fin n)),
      0 ≤ (if F C S then q ^ S.card * (1 - q) ^ (n - S.card) else 0) := by
    intro C S; split_ifs
    · exact hw S
    · exact le_rfl
  have hunion : Pr q (fun B => k ≤ (seededComponents G (W ∪ B) A).card) ≤
      ∑ C ∈ T, Pr q (F C) := by
    unfold Pr
    rw [Finset.sum_filter]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro S _
    split_ifs with hS
    · obtain ⟨C, hCinj, hCmem, hC⟩ := key_det G W A S hA hS
      have hCT : C ∈ T := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]; exact ⟨hCmem, hCinj⟩
      have hF : F C S := by
        intro i _ hsub
        obtain ⟨_, hpaths, _⟩ := hP C ⟨hCinj, hCmem⟩
        obtain ⟨a, b, hab, ha, hb⟩ := (hpaths i).2.1
        exact hC (P C i) a b hab ha hb hsub
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun C _ => ?_) hCT)
      · rw [if_pos hF]
      · split_ifs
        · exact hw S
        · exact le_rfl
    · exact Finset.sum_nonneg (fun C _ => by
        split_ifs
        · exact hw S
        · exact le_rfl)
  have hbound : ∀ C ∈ T, Pr q (F C) ≤ Real.exp (-((k : ℝ) * t / 4) * q ^ 2) := by
    intro C hC
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hC
    obtain ⟨hr, hpaths, hdisj⟩ := hP C ⟨hC.2, hC.1⟩
    have hdis : ∀ i ∈ (Finset.univ : Finset (Fin (r C))), ∀ j ∈ (Finset.univ : Finset (Fin (r C))),
        i ≠ j → Disjoint (P C i).interior (P C j).interior := by
      intro i _ j _ hij
      have h := hdisj i j hij
      refine Disjoint.mono ?_ ?_ h
      · intro x hx
        exact Finset.mem_sdiff.2 ⟨interior_sub _ hx, Finset.disjoint_left.1 (hpaths i).2.2 hx⟩
      · intro x hx
        exact Finset.mem_sdiff.2 ⟨interior_sub _ hx, Finset.disjoint_left.1 (hpaths j).2.2 hx⟩
    have hPr := Pr_avoid q (fun i => (P C i).interior) Finset.univ hdis
    show Pr q (fun S => ∀ i ∈ (Finset.univ : Finset (Fin (r C))), ¬ (P C i).interior ⊆ S) ≤ _
    rw [hPr]
    have hq2 : 0 ≤ 1 - q ^ 2 := by nlinarith
    calc ∏ i, (1 - q ^ (P C i).interior.card)
        ≤ ∏ _i : Fin (r C), (1 - q ^ 2) := by
          apply Finset.prod_le_prod
          · intro i _
            have : q ^ (P C i).interior.card ≤ 1 := pow_le_one₀ hq0 hq1
            linarith
          · intro i _
            have := pow_le_pow_of_le_one hq0 hq1
              (interior_card hC.2 hC.1 (P C i) (hpaths i).1 (hpaths i).2.1)
            linarith
      _ = (1 - q ^ 2) ^ (r C) := by simp
      _ ≤ (Real.exp (-q ^ 2)) ^ (r C) := by
          apply pow_le_pow_left₀ hq2
          linarith [Real.add_one_le_exp (-q ^ 2)]
      _ = Real.exp (-((r C : ℝ)) * q ^ 2) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((k : ℝ) * t / 4) * q ^ 2) := by
          apply Real.exp_le_exp.2
          nlinarith [sq_nonneg q]
  have hT : (T.card : ℝ) ≤ (n : ℝ) ^ k := by
    have h1 : T.card ≤ (Fintype.piFinset (fun _ : Fin k => seededComponents G W A)).card :=
      Finset.card_filter_le _ _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (seededComponents G W A).card ≤ n := by
      calc (seededComponents G W A).card ≤ (components G W).card := by
            unfold seededComponents; exact Finset.card_filter_le _ _
        _ ≤ W.card := by unfold components; exact Finset.card_image_le
        _ ≤ n := by simpa using Finset.card_le_univ W
    have h3 : T.card ≤ n ^ k := h1.trans (Nat.pow_le_pow_left h2 k)
    exact_mod_cast h3
  calc _ ≤ ∑ C ∈ T, Pr q (F C) := hunion
    _ ≤ ∑ _C ∈ T, Real.exp (-((k : ℝ) * t / 4) * q ^ 2) := Finset.sum_le_sum hbound
    _ = T.card * Real.exp (-((k : ℝ) * t / 4) * q ^ 2) := by simp
    _ ≤ (n : ℝ) ^ k * Real.exp (-((k : ℝ) * t / 4) * q ^ 2) := by
        apply mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le

end C2Aux

open Filter

lemma C2_sample_compl {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) :
    sampleProbability p E + sampleProbability p (fun W => ¬ E W) = 1 := by
  unfold sampleProbability
  have hm : MeasurableSet {S : Set (Fin n) | E S.toFinset} := (Set.toFinite _).measurableSet
  have := MeasureTheory.measureReal_add_measureReal_compl (μ := ProbabilityTheory.setBernoulli
    (Set.univ : Set (Fin n)) (probabilityParameter p)) hm
  rw [MeasureTheory.probReal_univ] at this
  convert this using 2
  rfl

theorem solution :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (n : ℕ → ℕ) (G : (j : ℕ) → SimpleGraph (Fin (n j))) (p t : ℕ → ℝ),
        Tendsto n atTop atTop →
        (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
        (∀ᶠ j in atTop, Tough (G j) (t j)) →
        Tendsto (fun j => p j ^ 2 * t j / Real.log (n j : ℝ)) atTop atTop →
        ∀ᶠ j in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ n j →
          ∀ U : Fin (roundCount k (p j) (t j) + 1) → Finset (Fin (n j)),
            WellJoined (G j) (sprinklingUnion U) (U 0) k (t j) →
            1 - Real.exp (-(k : ℝ) * c₂ * p j ^ 2 * t j) ≤
              sampleProbability (p j / 8) (fun B =>
                (seededComponents (G j) (sprinklingUnion U ∪ B) (U 0)).card ≤ k - 1) := by
  refine ⟨1 / 512, by norm_num, ?_⟩
  intro n G p t hn hp _hG hpt
  have hlogn : ∀ᶠ j in atTop, (1 : ℝ) ≤ Real.log (n j : ℝ) := by
    have : Tendsto (fun j => Real.log (n j : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    exact this.eventually_ge_atTop 1
  filter_upwards [hpt.eventually_ge_atTop 512, hlogn] with j h1 h2
  intro k hk hkn U hWJ
  have hl : 0 < Real.log (n j : ℝ) := by linarith
  have hpt' : 512 * Real.log (n j : ℝ) ≤ p j ^ 2 * t j := by
    rw [le_div_iff₀ hl] at h1; linarith
  have hA : U 0 ⊆ sprinklingUnion U := by
    unfold sprinklingUnion
    exact Finset.subset_biUnion_of_mem U (Finset.mem_univ 0)
  obtain ⟨hp0, hp1⟩ := hp j
  have hq : ((probabilityParameter (p j / 8) : unitInterval) : ℝ) = p j / 8 := by
    show max 0 (min 1 (p j / 8)) = p j / 8
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hbr := Aux.sampleProbability_eq_sum (p j / 8)
    (fun B => ¬ (seededComponents (G j) (sprinklingUnion U ∪ B) (U 0)).card ≤ k - 1)
  rw [hq] at hbr
  have hcore := C2Aux.core (G j) (sprinklingUnion U) (U 0) hA (t j) (p j / 8)
    (by linarith) (by linarith) hWJ
  have hbad : sampleProbability (p j / 8)
      (fun B => ¬ (seededComponents (G j) (sprinklingUnion U ∪ B) (U 0)).card ≤ k - 1) ≤
      (n j : ℝ) ^ k * Real.exp (-((k : ℝ) * t j / 4) * (p j / 8) ^ 2) := by
    rw [hbr]
    refine le_trans (le_of_eq ?_) hcore
    show C2Aux.Pr (p j / 8) _ = C2Aux.Pr (p j / 8) _
    exact C2Aux.Pr_congr _ (fun S => by omega)
  have hcomp := C2_sample_compl (p j / 8)
    (fun B => (seededComponents (G j) (sprinklingUnion U ∪ B) (U 0)).card ≤ k - 1)
  have hn0 : (0 : ℝ) < (n j : ℝ) := by
    have : (2 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast le_trans hk hkn
    linarith
  have hexp : (n j : ℝ) ^ k * Real.exp (-((k : ℝ) * t j / 4) * (p j / 8) ^ 2) ≤
      Real.exp (-(k : ℝ) * (1 / 512) * p j ^ 2 * t j) := by
    have e1 : (n j : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (n j : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hn0]
    rw [e1, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  linarith
