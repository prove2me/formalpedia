-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:19:02.364497+00:00
-- url     : https://prove2.me/submissions/56f05dcc-8213-47b4-b34a-20b849e2ee38

import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments

set_option autoImplicit false

namespace SignFreeOracle.Separation.PresAux

open QAlgorithms.Complexity SignFreeOracle.Separation

variable {N : ℕ}

noncomputable def cset (C : Finset (Fin N × Fin N)) : Finset (Equiv.Perm (Fin N)) := by
  classical
  exact Finset.univ.filter fun π => ∀ p ∈ C, π p.1 = p.2

theorem mem_cset {C : Finset (Fin N × Fin N)} {π : Equiv.Perm (Fin N)} :
    π ∈ cset C ↔ ∀ p ∈ C, π p.1 = p.2 := by
  classical
  unfold cset
  simp

theorem cset_union (A B : Finset (Fin N × Fin N)) : cset (A ∪ B) = cset A ∩ cset B := by
  classical
  ext π
  simp only [mem_cset, Finset.mem_inter, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp

theorem cset_anti {A B : Finset (Fin N × Fin N)} (h : A ⊆ B) : cset B ⊆ cset A := by
  intro π hπ
  rw [mem_cset] at hπ ⊢
  exact fun p hp => hπ p (h hp)

theorem card_swap_le (C : Finset (Fin N × Fin N)) (x y y' : Fin N)
    (hy : ∀ u, (u, y) ∉ C) (hy' : ∀ u, (u, y') ∉ C) :
    (cset (insert (x, y') C)).card ≤ (cset (insert (x, y) C)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun π => Equiv.swap y' y * π)
  · intro π hπ
    simp only [Finset.mem_coe, mem_cset, Finset.mem_insert] at hπ ⊢
    rintro p (rfl | hp)
    · simp [hπ (x, y') (Or.inl rfl)]
    · have h1 := hπ p (Or.inr hp)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; apply hy' p.1; rw [← h]; exact hp
      · intro h; apply hy p.1; rw [← h]; exact hp
  · intro a _ b _ h
    exact mul_left_cancel h

theorem card_cset_le_insert (C : Finset (Fin N × Fin N)) (p : Fin N × Fin N)
    (hne : (cset (insert p C)).Nonempty) :
    (cset C).card ≤ N * (cset (insert p C)).card := by
  classical
  obtain ⟨π0, hπ0⟩ := hne
  rw [mem_cset] at hπ0
  obtain ⟨x, y⟩ := p
  have hN : 1 ≤ N := by have := x.2; omega
  by_cases hx : ∃ y', (x, y') ∈ C
  · obtain ⟨y', hy'⟩ := hx
    have hyy : y' = y := by
      have h1 := hπ0 _ (Finset.mem_insert_of_mem hy')
      have h2 := hπ0 _ (Finset.mem_insert_self _ _)
      simp at h1 h2; rw [← h1, h2]
    subst hyy
    rw [Finset.insert_eq_of_mem hy']
    calc (cset C).card = 1 * (cset C).card := (one_mul _).symm
      _ ≤ N * (cset C).card := Nat.mul_le_mul_right _ hN
  · push Not at hx
    have hy : ∀ u, (u, y) ∉ C := by
      intro u hu
      have h1 := hπ0 _ (Finset.mem_insert_of_mem hu)
      have h2 := hπ0 _ (Finset.mem_insert_self _ _)
      simp only at h1 h2
      have : u = x := π0.injective (h1.trans h2.symm)
      subst this
      exact hx y hu
    have hsub : cset C ⊆ (Finset.univ : Finset (Fin N)).biUnion
        (fun y' => cset (insert (x, y') C)) := by
      intro π hπ
      rw [Finset.mem_biUnion]
      refine ⟨π x, Finset.mem_univ _, ?_⟩
      rw [mem_cset] at hπ ⊢
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · rfl
      · exact hπ q hq
    have hle : ∀ y', (cset (insert (x, y') C)).card ≤ (cset (insert (x, y) C)).card := by
      intro y'
      by_cases hy' : ∀ u, (u, y') ∉ C
      · exact card_swap_le C x y y' hy hy'
      · push Not at hy'
        obtain ⟨u, hu⟩ := hy'
        have : cset (insert (x, y') C) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro π hπ
          rw [mem_cset] at hπ
          have h1 := hπ _ (Finset.mem_insert_of_mem hu)
          have h2 := hπ _ (Finset.mem_insert_self _ _)
          simp only at h1 h2
          have : u = x := π.injective (h1.trans h2.symm)
          subst this
          exact hx y' hu
        rw [this]; simp
    calc (cset C).card ≤ ((Finset.univ : Finset (Fin N)).biUnion
          (fun y' => cset (insert (x, y') C))).card := Finset.card_le_card hsub
      _ ≤ ∑ y' : Fin N, (cset (insert (x, y') C)).card := Finset.card_biUnion_le
      _ ≤ ∑ _y' : Fin N, (cset (insert (x, y) C)).card := Finset.sum_le_sum (fun y' _ => hle y')
      _ = N * (cset (insert (x, y) C)).card := by simp

theorem card_cset_le_union (A B : Finset (Fin N × Fin N)) (hne : (cset (A ∪ B)).Nonempty) :
    (cset A).card ≤ N ^ B.card * (cset (A ∪ B)).card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert p B hp ih =>
    rw [Finset.union_insert] at hne ⊢
    have hne' : (cset (A ∪ B)).Nonempty :=
      hne.mono (cset_anti (Finset.subset_insert _ _))
    have h1 := ih hne'
    have h2 := card_cset_le_insert (A ∪ B) p hne
    rw [Finset.card_insert_of_notMem hp, pow_succ]
    calc (cset A).card ≤ N ^ B.card * (cset (A ∪ B)).card := h1
      _ ≤ N ^ B.card * (N * (cset (insert p (A ∪ B))).card) := Nat.mul_le_mul_left _ h2
      _ = N ^ B.card * N * (cset (insert p (A ∪ B))).card := by ring

theorem card_le_of_consistent (C : Finset (Fin N × Fin N)) (hne : (cset C).Nonempty) :
    C.card ≤ N := by
  classical
  obtain ⟨π0, hπ0⟩ := hne
  rw [mem_cset] at hπ0
  have : C ⊆ Finset.univ.image (fun x => (x, π0 x)) := by
    intro p hp
    rw [Finset.mem_image]
    exact ⟨p.1, Finset.mem_univ _, by rw [hπ0 p hp]⟩
  calc C.card ≤ (Finset.univ.image (fun x => (x, π0 x))).card := Finset.card_le_card this
    _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
    _ = N := by simp

theorem card_cset_mul_descFactorial (C : Finset (Fin N × Fin N)) (hne : (cset C).Nonempty) :
    (cset C).card * N.descFactorial C.card ≤ N.factorial := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    have : cset (∅ : Finset (Fin N × Fin N)) = Finset.univ := by
      ext π; simp [mem_cset]
    rw [this]; simp [Fintype.card_perm]
  | insert p C hp ih =>
    have hne' : (cset C).Nonempty := hne.mono (cset_anti (Finset.subset_insert _ _))
    have ih' := ih hne'
    obtain ⟨π0, hπ0⟩ := hne
    rw [mem_cset] at hπ0
    obtain ⟨x, y⟩ := p
    have hx : ∀ v, (x, v) ∉ C := by
      intro v hv
      have h1 := hπ0 _ (Finset.mem_insert_of_mem hv)
      have h2 := hπ0 _ (Finset.mem_insert_self _ _)
      simp only at h1 h2
      have : v = y := h1.symm.trans h2
      subst this; exact hp hv
    have hy : ∀ u, (u, y) ∉ C := by
      intro u hu
      have h1 := hπ0 _ (Finset.mem_insert_of_mem hu)
      have h2 := hπ0 _ (Finset.mem_insert_self _ _)
      simp only at h1 h2
      have : u = x := π0.injective (h1.trans h2.symm)
      subst this; exact hp hu
    set Y := (Finset.univ : Finset (Fin N)) \ C.image Prod.snd with hYdef
    have hYc : N - C.card ≤ Y.card := by
      rw [hYdef, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin]
      have := Finset.card_image_le (s := C) (f := Prod.snd)
      omega
    have hkey : (N - C.card) * (cset (insert (x, y) C)).card ≤ (cset C).card := by
      have hdisj : (Y : Set (Fin N)).PairwiseDisjoint (fun y' => cset (insert (x, y') C)) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro π h1 h2
        rw [mem_cset] at h1 h2
        exact hab ((h1 _ (Finset.mem_insert_self _ _)).symm.trans (h2 _ (Finset.mem_insert_self _ _)))
      have hsub : Y.biUnion (fun y' => cset (insert (x, y') C)) ⊆ cset C := by
        intro π hπ
        rw [Finset.mem_biUnion] at hπ
        obtain ⟨_, _, h⟩ := hπ
        exact cset_anti (Finset.subset_insert _ _) h
      have hge : ∀ y' ∈ Y, (cset (insert (x, y) C)).card ≤ (cset (insert (x, y') C)).card := by
        intro y' hy'
        apply card_swap_le C x y' y
        · intro u hu
          rw [hYdef, Finset.mem_sdiff] at hy'
          exact hy'.2 (Finset.mem_image.2 ⟨_, hu, rfl⟩)
        · exact hy
      calc (N - C.card) * (cset (insert (x, y) C)).card
          ≤ Y.card * (cset (insert (x, y) C)).card := Nat.mul_le_mul_right _ hYc
        _ = ∑ _y' ∈ Y, (cset (insert (x, y) C)).card := by simp
        _ ≤ ∑ y' ∈ Y, (cset (insert (x, y') C)).card := Finset.sum_le_sum hge
        _ = (Y.biUnion (fun y' => cset (insert (x, y') C))).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (cset C).card := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp, Nat.descFactorial_succ]
    calc (cset (insert (x, y) C)).card * ((N - C.card) * N.descFactorial C.card)
        = ((N - C.card) * (cset (insert (x, y) C)).card) * N.descFactorial C.card := by ring
      _ ≤ (cset C).card * N.descFactorial C.card := Nat.mul_le_mul_right _ hkey
      _ ≤ N.factorial := ih'

open DynOracleConn in
theorem tree_truth {Q Ans R : Type} (T : ProbeTree Q Ans R) (O : Q → Ans) :
    ∀ e ∈ T.transcript O, O e.1 = e.2 := by
  induction T with
  | done r => intro e he; simp [ProbeTree.transcript] at he
  | probe q k ih =>
    intro e he
    simp only [ProbeTree.transcript, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih _ e he

open DynOracleConn in
theorem tree_agree {Q Ans R : Type} (T : ProbeTree Q Ans R) (O O' : Q → Ans)
    (h : ∀ e ∈ T.transcript O, O' e.1 = e.2) :
    T.transcript O' = T.transcript O ∧ T.run O' = T.run O := by
  induction T with
  | done r => simp [ProbeTree.transcript, ProbeTree.run]
  | probe q k ih =>
    have hq : O' q = O q := h (q, O q) (by simp [ProbeTree.transcript])
    have h' : ∀ e ∈ (k (O q)).transcript O, O' e.1 = e.2 := by
      intro e he; exact h e (by simp [ProbeTree.transcript, he])
    obtain ⟨h1, h2⟩ := ih (O q) h'
    simp only [ProbeTree.transcript, ProbeTree.run, hq, h1, h2, and_self]

noncomputable def revealed (l : List ((Bool × Fin N) × Fin N)) : Finset (Fin N × Fin N) := by
  classical
  exact (l.map fun e => if e.1.1 then (e.1.2, e.2) else (e.2, e.1.2)).toFinset

theorem revealed_card (l : List ((Bool × Fin N) × Fin N)) : (revealed l).card ≤ l.length := by
  classical
  unfold revealed
  exact (List.toFinset_card_le _).trans (by simp)

open DynOracleConn in
theorem mem_cset_revealed (T : ProbeTree (Bool × Fin N) (Fin N) Bool) (π π' : Equiv.Perm (Fin N)) :
    π' ∈ cset (revealed (T.transcript (permutationAnswer π))) ↔
      T.transcript (permutationAnswer π') = T.transcript (permutationAnswer π) := by
  classical
  constructor
  · intro h
    rw [mem_cset] at h
    refine (tree_agree T _ _ ?_).1
    intro e he
    have hp := h (if e.1.1 then (e.1.2, e.2) else (e.2, e.1.2)) (by
      unfold revealed; simp only [List.mem_toFinset, List.mem_map]; exact ⟨e, he, rfl⟩)
    unfold permutationAnswer
    by_cases hb : e.1.1
    · simp only [hb, if_true] at hp ⊢; exact hp
    · simp only [hb, if_false, Bool.false_eq_true] at hp ⊢
      rw [Equiv.symm_apply_eq]; exact hp.symm
  · intro h
    rw [mem_cset]
    intro p hp
    unfold revealed at hp
    simp only [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    rw [← h] at he
    have ht := tree_truth T (permutationAnswer π') e he
    unfold permutationAnswer at ht
    by_cases hb : e.1.1
    · simp only [hb, if_true] at ht ⊢; exact ht
    · simp only [hb, if_false, Bool.false_eq_true] at ht ⊢
      rw [← ht]; simp

noncomputable def extSet (σ : PartialLabel N) : Finset (Equiv.Perm (Fin N)) := by
  classical
  exact Finset.univ.filter (Extends σ)

noncomputable def graphOf (σ : PartialLabel N) : Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun p => σ.val p.1 = some p.2

theorem extSet_eq (σ : PartialLabel N) : extSet σ = cset (graphOf σ) := by
  classical
  ext π
  rw [mem_cset]
  unfold extSet graphOf Extends
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h p hp; exact h p.1 p.2 hp
  · intro h v y hv; exact h (v, y) hv

theorem extensionMean_eq (σ : PartialLabel N) (f : Equiv.Perm (Fin N) → ℝ) :
    extensionMean σ f = (∑ π ∈ extSet σ, f π) / ((extSet σ).card : ℝ) := rfl

def Dense (δ : ℝ) (σ : PartialLabel N) (F : Finset (Equiv.Perm (Fin N))) : Prop :=
  ∀ B : Finset (Fin N × Fin N), (extSet σ ∩ cset B).Nonempty →
    ((F ∩ cset B).card : ℝ) ≤
      F.card * (((extSet σ ∩ cset B).card : ℝ) / (extSet σ).card) ^ (1 - δ)

open DynOracleConn in
theorem dense_tree (σ : PartialLabel N) (F : Finset (Equiv.Perm (Fin N))) (hF : F ⊆ extSet σ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hD : Dense δ σ F)
    (T : ProbeTree (Bool × Fin N) (Fin N) Bool) (q : ℕ) (hT : ∀ O, T.cost O ≤ q) (b : Bool)
    (hN : 1 ≤ N) :
    (N : ℝ) ^ (-((q : ℝ) * δ)) * ((F.filter fun π => T.run (permutationAnswer π) = b).card : ℝ) *
        (extSet σ).card ≤
      ((extSet σ).filter fun π => T.run (permutationAnswer π) = b).card * F.card := by
  classical
  by_cases hFe : F = ∅
  · subst hFe; simp
  set X := extSet σ with hX
  set τ : Equiv.Perm (Fin N) → List ((Bool × Fin N) × Fin N) :=
    fun π => T.transcript (permutationAnswer π) with hτ
  set Fb := F.filter fun π => T.run (permutationAnswer π) = b with hFb
  set Xb := X.filter fun π => T.run (permutationAnswer π) = b with hXb
  set I := Fb.image τ with hI
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.2 hFe
  have hXpos : (0 : ℝ) < X.card := by
    obtain ⟨π, hπ⟩ := hFne
    exact_mod_cast Finset.card_pos.2 ⟨π, hF hπ⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hrun : ∀ π π', τ π' = τ π → T.run (permutationAnswer π') = T.run (permutationAnswer π) := by
    intro π π' h
    refine (tree_agree T _ _ ?_).2
    intro e he
    have he' : e ∈ T.transcript (permutationAnswer π') := by
      have : T.transcript (permutationAnswer π') = T.transcript (permutationAnswer π) := h
      rw [this]; exact he
    exact tree_truth T (permutationAnswer π') e he'
  have hclass : ∀ l ∈ I,
      (N : ℝ) ^ (-((q : ℝ) * δ)) * ((Fb.filter fun π => τ π = l).card : ℝ) * X.card ≤
        ((Xb.filter fun π => τ π = l).card : ℝ) * F.card := by
    intro l hl
    rw [hI, Finset.mem_image] at hl
    obtain ⟨π0, hπ0, rfl⟩ := hl
    have hπ0F : π0 ∈ F := (Finset.mem_filter.1 hπ0).1
    set B := revealed (τ π0) with hB
    have hsub1 : (Fb.filter fun π => τ π = τ π0) ⊆ F ∩ cset B := by
      intro π hπ
      simp only [Finset.mem_filter, hFb] at hπ
      exact Finset.mem_inter.2 ⟨hπ.1.1, (mem_cset_revealed T π0 π).2 hπ.2⟩
    have hsub2 : X ∩ cset B ⊆ Xb.filter fun π => τ π = τ π0 := by
      intro π hπ
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hπ
      have h3 := (mem_cset_revealed T π0 π).1 h2
      simp only [Finset.mem_filter, hXb]
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [hrun π0 π h3]
      exact (Finset.mem_filter.1 hπ0).2
    have hne : (X ∩ cset B).Nonempty :=
      ⟨π0, Finset.mem_inter.2 ⟨hF hπ0F, (mem_cset_revealed T π0 π0).2 rfl⟩⟩
    have hdens := hD B hne
    have hBq : B.card ≤ q := (revealed_card _).trans (hT _)
    have hcnt : X.card ≤ N ^ B.card * (X ∩ cset B).card := by
      have := card_cset_le_union (graphOf σ) B (by rw [cset_union, ← extSet_eq]; exact hne)
      rw [cset_union, ← extSet_eq] at this
      exact this
    set ρ : ℝ := ((X ∩ cset B).card : ℝ) / X.card with hρ
    have hρpos : 0 < ρ := div_pos (by exact_mod_cast Finset.card_pos.2 hne) hXpos
    have hρlow : (N : ℝ) ^ (-(q : ℝ)) ≤ ρ := by
      rw [hρ, le_div_iff₀ hXpos]
      have h1 : (X.card : ℝ) ≤ (N : ℝ) ^ (q : ℝ) * (X ∩ cset B).card := by
        have : (X.card : ℝ) ≤ (N : ℝ) ^ B.card * (X ∩ cset B).card := by exact_mod_cast hcnt
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [Real.rpow_natCast]
        exact pow_le_pow_right₀ hN1 hBq
      rw [Real.rpow_neg (by linarith)]
      have hpow : 0 < (N : ℝ) ^ (q : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      rw [inv_mul_le_iff₀ hpow]
      linarith
    have hρpow : ρ ^ (1 - δ) ≤ ρ * (N : ℝ) ^ ((q : ℝ) * δ) := by
      rw [Real.rpow_sub hρpos, Real.rpow_one, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hρpos.le
      rw [← Real.rpow_neg hρpos.le]
      calc ρ ^ (-δ) ≤ ((N : ℝ) ^ (-(q : ℝ))) ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) _) hρlow (by linarith)
        _ = (N : ℝ) ^ ((q : ℝ) * δ) := by
            rw [← Real.rpow_mul (by linarith)]; ring_nf
    have hA : ((Fb.filter fun π => τ π = τ π0).card : ℝ) ≤ F.card * (ρ * (N : ℝ) ^ ((q : ℝ) * δ)) :=
      (Nat.cast_le.2 (Finset.card_le_card hsub1)).trans
        (hdens.trans (mul_le_mul_of_nonneg_left hρpow (by positivity)))
    have hB2 : ((X ∩ cset B).card : ℝ) ≤ ((Xb.filter fun π => τ π = τ π0).card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card hsub2)
    have hNq : 0 < (N : ℝ) ^ ((q : ℝ) * δ) := Real.rpow_pos_of_pos (by linarith) _
    have hinv : (N : ℝ) ^ (-((q : ℝ) * δ)) * (N : ℝ) ^ ((q : ℝ) * δ) = 1 := by
      rw [Real.rpow_neg (by linarith), inv_mul_cancel₀ hNq.ne']
    calc (N : ℝ) ^ (-((q : ℝ) * δ)) * ((Fb.filter fun π => τ π = τ π0).card : ℝ) * X.card
        ≤ (N : ℝ) ^ (-((q : ℝ) * δ)) * (F.card * (ρ * (N : ℝ) ^ ((q : ℝ) * δ))) * X.card := by
          gcongr
      _ = F.card * (ρ * X.card) := by
          rw [show (N : ℝ) ^ (-((q : ℝ) * δ)) * (F.card * (ρ * (N : ℝ) ^ ((q : ℝ) * δ))) * X.card
            = ((N : ℝ) ^ (-((q : ℝ) * δ)) * (N : ℝ) ^ ((q : ℝ) * δ)) * (F.card * (ρ * X.card)) by ring,
            hinv, one_mul]
      _ = F.card * ((X ∩ cset B).card : ℝ) := by
          rw [hρ, div_mul_cancel₀ _ hXpos.ne']
      _ ≤ ((Xb.filter fun π => τ π = τ π0).card : ℝ) * F.card := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hB2 (by positivity)
  have hFsum : (Fb.card : ℝ) = ∑ l ∈ I, ((Fb.filter fun π => τ π = l).card : ℝ) := by
    rw [Finset.card_eq_sum_card_image τ Fb]; push_cast; rfl
  have hXsum : ∑ l ∈ I, ((Xb.filter fun π => τ π = l).card : ℝ) ≤ Xb.card := by
    have hdisj : (I : Set _).PairwiseDisjoint (fun l => Xb.filter fun π => τ π = l) := by
      intro a _ b' _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      exact hab ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have := Finset.card_biUnion hdisj
    have hs : I.biUnion (fun l => Xb.filter fun π => τ π = l) ⊆ Xb := by
      intro π hπ
      rw [Finset.mem_biUnion] at hπ
      obtain ⟨_, _, h⟩ := hπ
      exact (Finset.mem_filter.1 h).1
    have h2 := Finset.card_le_card hs
    rw [this] at h2
    exact_mod_cast h2
  calc (N : ℝ) ^ (-((q : ℝ) * δ)) * (Fb.card : ℝ) * X.card
      = ∑ l ∈ I, (N : ℝ) ^ (-((q : ℝ) * δ)) * ((Fb.filter fun π => τ π = l).card : ℝ) * X.card := by
        rw [hFsum, Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ l ∈ I, ((Xb.filter fun π => τ π = l).card : ℝ) * F.card := Finset.sum_le_sum hclass
    _ = (∑ l ∈ I, ((Xb.filter fun π => τ π = l).card : ℝ)) * F.card := by rw [Finset.sum_mul]
    _ ≤ Xb.card * F.card := mul_le_mul_of_nonneg_right hXsum (by positivity)

theorem sum_accept {Input : Type} (A : RandomQuery (Bool × Fin N) (Fin N) Input) (z : Input)
    (S : Finset (Equiv.Perm (Fin N))) :
    ∑ π ∈ S, A.accept (permutationAnswer π) z =
      (∑ r : Bits A.coins, ((S.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ)) /
        2 ^ A.coins := by
  classical
  unfold RandomQuery.accept
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]

theorem piece_bound (σ : PartialLabel N) (F : Finset (Equiv.Perm (Fin N))) (hF : F ⊆ extSet σ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hD : Dense δ σ F) (q : ℕ) {Input : Type}
    (A : RandomQuery (Bool × Fin N) (Fin N) Input) (hA : A.budget q) (z : Input) (hN : 1 ≤ N) :
    |∑ π ∈ F, A.accept (permutationAnswer π) z -
        F.card * extensionMean σ (fun π => A.accept (permutationAnswer π) z)| ≤
      F.card * (1 - (N : ℝ) ^ (-((q : ℝ) * δ))) := by
  classical
  by_cases hFe : F = ∅
  · subst hFe; simp
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.2 hFe
  set X := extSet σ with hX
  have hXpos : (0 : ℝ) < X.card := by
    obtain ⟨π, hπ⟩ := hFne
    exact_mod_cast Finset.card_pos.2 ⟨π, hF hπ⟩
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 hFne
  set κ := (N : ℝ) ^ (-((q : ℝ) * δ)) with hκ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1
    (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; nlinarith)
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (by linarith) _
  have hcoin : ∀ r : Bits A.coins,
      |((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) * X.card -
        ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) * F.card| ≤
        (1 - κ) * (F.card * X.card) := by
    intro r
    have ht := dense_tree σ F hF δ hδ hD (A.tree z r) q (fun O => hA z r O) true hN
    have hf := dense_tree σ F hF δ hδ hD (A.tree z r) q (fun O => hA z r O) false hN
    rw [← hκ, ← hX] at ht hf
    have hcF := Finset.card_filter_add_card_filter_not
      (s := F) (fun π => (A.tree z r).run (permutationAnswer π) = true)
    have hcX := Finset.card_filter_add_card_filter_not
      (s := X) (fun π => (A.tree z r).run (permutationAnswer π) = true)
    simp only [Bool.not_eq_true] at hcF hcX
    have hcF' : ((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) +
        ((F.filter fun π => (A.tree z r).run (permutationAnswer π) = false).card : ℝ)
        = F.card := by exact_mod_cast hcF
    have hcX' : ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) +
        ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = false).card : ℝ)
        = X.card := by exact_mod_cast hcX
    have huF : ((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) ≤ F.card := by
      have := Finset.card_filter_le F (fun π => (A.tree z r).run (permutationAnswer π) = true)
      exact_mod_cast this
    have huF0 : (0 : ℝ) ≤ ((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) :=
      Nat.cast_nonneg _
    generalize ((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) = uF at *
    generalize ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) = uX at *
    generalize ((F.filter fun π => (A.tree z r).run (permutationAnswer π) = false).card : ℝ) = vF at *
    generalize ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = false).card : ℝ) = vX at *
    have e1 : vF = F.card - uF := by linarith
    have e2 : vX = X.card - uX := by linarith
    subst e1 e2
    have p1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hκ1) huF0) hXpos.le
    have p2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hκ1) (sub_nonneg.2 huF)) hXpos.le
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  rw [extensionMean_eq, ← hX, sum_accept, sum_accept]
  have h2 : (0 : ℝ) < 2 ^ A.coins := by positivity
  have hcard : (Finset.univ : Finset (Bits A.coins)).card = 2 ^ A.coins := by simp
  have key : (∑ r : Bits A.coins, ((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ)) /
        2 ^ A.coins - F.card * ((∑ r : Bits A.coins,
          ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ)) / 2 ^ A.coins / X.card)
      = (∑ r : Bits A.coins, (((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) * X.card -
        ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) * F.card)) /
          (2 ^ A.coins * X.card) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    field_simp
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ A.coins * X.card),
    div_le_iff₀ (by positivity)]
  calc |∑ r : Bits A.coins, (((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) * X.card -
        ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) * F.card)|
      ≤ ∑ r : Bits A.coins, |((F.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) * X.card -
        ((X.filter fun π => (A.tree z r).run (permutationAnswer π) = true).card : ℝ) * F.card| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Bits A.coins, (1 - κ) * (F.card * X.card) := Finset.sum_le_sum (fun r _ => hcoin r)
    _ = F.card * (1 - κ) * (2 ^ A.coins * X.card) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

noncomputable instance instDecEqPL : DecidableEq (PartialLabel N) := Classical.decEq _

noncomputable def labelOf (C : Finset (Fin N × Fin N)) (π0 : Equiv.Perm (Fin N)) : PartialLabel N := by
  classical
  exact ⟨fun x => if x ∈ C.image Prod.fst then some (π0 x) else none, by
    intro i j y hi hj
    simp only at hi hj
    by_cases h1 : i ∈ C.image Prod.fst
    · by_cases h2 : j ∈ C.image Prod.fst
      · rw [if_pos h1] at hi; rw [if_pos h2] at hj
        exact π0.injective (Option.some_injective _ (hi.trans hj.symm))
      · rw [if_neg h2] at hj; exact absurd hj (by simp)
    · rw [if_neg h1] at hi; exact absurd hi (by simp)⟩

theorem extSet_labelOf (C : Finset (Fin N × Fin N)) (π0 : Equiv.Perm (Fin N)) (h0 : π0 ∈ cset C) :
    extSet (labelOf C π0) = cset C := by
  classical
  rw [mem_cset] at h0
  ext π
  rw [mem_cset]
  unfold extSet labelOf Extends
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h p hp
    have := h p.1 p.2
    rw [if_pos (Finset.mem_image.2 ⟨p, hp, rfl⟩), h0 p hp] at this
    exact this rfl
  · intro h v y hv
    by_cases hm : v ∈ C.image Prod.fst
    · rw [if_pos hm] at hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
      rw [h p hp, ← Option.some_injective _ hv, h0 p hp]
    · rw [if_neg hm] at hv; exact absurd hv (by simp)

theorem size_labelOf (C : Finset (Fin N × Fin N)) (π0 : Equiv.Perm (Fin N)) :
    (labelOf C π0).size ≤ C.card := by
  classical
  unfold PartialLabel.size
  refine le_trans ?_ (Finset.card_image_le (s := C) (f := Prod.fst))
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  unfold labelOf at hv
  by_contra hm
  simp [hm] at hv

theorem cset_empty : cset (∅ : Finset (Fin N × Fin N)) = Finset.univ := by
  ext π; simp [mem_cset]

theorem card_perm_eq : (Finset.univ : Finset (Equiv.Perm (Fin N))).card = N.factorial := by
  simp [Fintype.card_perm]

theorem dense_union (δ : ℝ) (σ : PartialLabel N) (F1 F2 : Finset (Equiv.Perm (Fin N)))
    (h1 : Dense δ σ F1) (h2 : Dense δ σ F2) (hd : Disjoint F1 F2) : Dense δ σ (F1 ∪ F2) := by
  classical
  intro B hB
  have e1 := h1 B hB
  have e2 := h2 B hB
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
    (Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)),
    Finset.card_union_of_disjoint hd]
  push_cast
  linarith

theorem dense_empty (δ : ℝ) (σ : PartialLabel N) : Dense δ σ ∅ := by
  intro B _; simp

set_option maxHeartbeats 1000000 in
theorem decomp (δ : ℝ) (hδ : 0 ≤ δ) (θ : ℝ) (hθ : 0 < θ) (t : ℕ)
    (H : ∀ k : ℕ, k ≤ N → δ * Real.log (N.descFactorial k) < Real.log (N.factorial / θ) → k ≤ t) :
    ∀ R : Finset (Equiv.Perm (Fin N)), ∃ c : Equiv.Perm (Fin N) → Option (PartialLabel N),
      (∀ π ∈ R, ∀ σ, c π = some σ → π ∈ extSet σ ∧ σ.size ≤ t) ∧
      (∀ σ, Dense δ σ (R.filter fun π => c π = some σ)) ∧
      ((R.filter fun π => c π = none).card : ℝ) < θ := by
  classical
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
  by_cases hR : (R.card : ℝ) < θ
  · refine ⟨fun _ => none, ?_, ?_, ?_⟩
    · intro π _ σ h; simp at h
    · intro σ
      have : (R.filter fun _ => (none : Option (PartialLabel N)) = some σ) = ∅ := by
        ext; simp
      rw [this]; exact dense_empty δ σ
    · simpa using hR
  push Not at hR
  have hRpos : (0 : ℝ) < R.card := lt_of_lt_of_le hθ hR
  set M : ℝ := (N.factorial : ℝ) with hM
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast Nat.factorial_pos N
  have hcardM : ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ) = M := by
    rw [card_perm_eq]
  set V := (Finset.univ : Finset (Finset (Fin N × Fin N))).filter fun C =>
     C = ∅ ∨ (R.card : ℝ) * (((cset C).card : ℝ) / M) ^ (1 - δ) < ((R ∩ cset C).card : ℝ) with hVdef
  have hV : V.Nonempty := ⟨∅, by simp [hVdef]⟩
  obtain ⟨C0, hC0V, hmax⟩ := Finset.exists_max_image V Finset.card hV
  have hC0' : C0 = ∅ ∨ (R.card : ℝ) * (((cset C0).card : ℝ) / M) ^ (1 - δ) <
      ((R ∩ cset C0).card : ℝ) := (Finset.mem_filter.1 hC0V).2
  set P := R ∩ cset C0 with hP
  have hviol : (R.card : ℝ) * (((cset C0).card : ℝ) / M) ^ (1 - δ) ≤ (P.card : ℝ) := by
    rcases hC0' with h | h
    · subst h
      rw [hP, cset_empty, Finset.inter_univ, hcardM, div_self hMpos.ne', Real.one_rpow, mul_one]
    · exact h.le
  have hPne : P.Nonempty := by
    rcases hC0' with h | h
    · subst h
      rw [hP, cset_empty, Finset.inter_univ]
      exact Finset.card_pos.1 (by exact_mod_cast hRpos)
    · apply Finset.card_pos.1
      have : (0 : ℝ) ≤ (R.card : ℝ) * (((cset C0).card : ℝ) / M) ^ (1 - δ) :=
        mul_nonneg hRpos.le (Real.rpow_nonneg (by positivity) _)
      exact_mod_cast (lt_of_le_of_lt this h)
  obtain ⟨π0, hπ0P⟩ := hPne
  have hπ0C : π0 ∈ cset C0 := (Finset.mem_inter.1 hπ0P).2
  set σ0 := labelOf C0 π0 with hσ0
  have hext0 : extSet σ0 = cset C0 := extSet_labelOf C0 π0 hπ0C
  have hb : (0 : ℝ) < (cset C0).card := by exact_mod_cast Finset.card_pos.2 ⟨π0, hπ0C⟩
  have hsize : σ0.size ≤ t := by
    refine le_trans (size_labelOf C0 π0) ?_
    rcases hC0' with h | h
    · rw [h]; simp
    · have hCN : C0.card ≤ N := card_le_of_consistent C0 ⟨π0, hπ0C⟩
      apply H C0.card hCN
      have hD0 : 0 < N.descFactorial C0.card := Nat.descFactorial_pos.2 hCN
      have hcnt := card_cset_mul_descFactorial C0 ⟨π0, hπ0C⟩
      have hDpos : (0 : ℝ) < (N.descFactorial C0.card : ℝ) := by exact_mod_cast hD0
      have heD : ((cset C0).card : ℝ) * (N.descFactorial C0.card : ℝ) ≤ M := by
        rw [hM]; exact_mod_cast hcnt
      have hx : ((R ∩ cset C0).card : ℝ) ≤ ((cset C0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      generalize ((cset C0).card : ℝ) = e at *
      generalize (N.descFactorial C0.card : ℝ) = D at *
      have hDle : D ≤ M / e := by
        rw [le_div_iff₀ hb]; linarith
      have hemp : 0 < e / M := div_pos hb hMpos
      have hsp : (e / M) ^ (1 - δ) = (e / M) * (e / M) ^ (-δ) := by
        rw [sub_eq_add_neg, Real.rpow_add hemp, Real.rpow_one]
      have h1 : (R.card : ℝ) * ((e / M) * (e / M) ^ (-δ)) < e := by
        rw [← hsp]; exact lt_of_lt_of_le h hx
      have h2 : (R.card : ℝ) * (e / M) ^ (-δ) < M := by
        have : (R.card : ℝ) * ((e / M) * (e / M) ^ (-δ)) = (e / M) * ((R.card : ℝ) * (e / M) ^ (-δ)) := by ring
        rw [this] at h1
        have h3 : (e / M) * ((R.card : ℝ) * (e / M) ^ (-δ)) < (e / M) * M := by
          rw [div_mul_cancel₀ _ hMpos.ne']; exact h1
        exact lt_of_mul_lt_mul_left h3 hemp.le
      have h4 : (e / M) ^ (-δ) = (M / e) ^ δ := by
        rw [Real.rpow_neg hemp.le, ← Real.inv_rpow hemp.le, inv_div]
      rw [h4] at h2
      have h5 : D ^ δ ≤ (M / e) ^ δ := Real.rpow_le_rpow hDpos.le hDle hδ
      have h6 : D ^ δ < M / θ := by
        rw [lt_div_iff₀ hθ]
        calc D ^ δ * θ ≤ (M / e) ^ δ * R.card :=
              mul_le_mul h5 hR hθ.le (Real.rpow_nonneg (by positivity) _)
          _ < M := by linarith
      rw [← Real.log_rpow hDpos]
      exact Real.log_lt_log (Real.rpow_pos_of_pos hDpos _) h6
  have hdense : Dense δ σ0 P := by
    intro B hB
    rw [hext0] at hB ⊢
    rw [← cset_union] at hB ⊢
    have hPB : P ∩ cset B = R ∩ cset (C0 ∪ B) := by
      rw [hP, cset_union, Finset.inter_assoc]
    rw [hPB]
    by_cases hsub : B ⊆ C0
    · rw [Finset.union_eq_left.2 hsub, div_self hb.ne', Real.one_rpow, mul_one]
    · have hlt : C0.card < (C0 ∪ B).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.subset_union_left, fun h => hsub ?_⟩
        exact fun x hx => h (Finset.mem_union_right _ hx)
      have hnot : C0 ∪ B ∉ V := fun h => absurd (hmax _ h) (by omega)
      have hns : ¬ ((R.card : ℝ) * (((cset (C0 ∪ B)).card : ℝ) / M) ^ (1 - δ) <
          ((R ∩ cset (C0 ∪ B)).card : ℝ)) := by
        intro h; apply hnot; rw [hVdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr h⟩
      push Not at hns
      have ha : (0 : ℝ) < (cset (C0 ∪ B)).card := by exact_mod_cast Finset.card_pos.2 hB
      have hsplit : (((cset (C0 ∪ B)).card : ℝ) / M) ^ (1 - δ) =
          (((cset C0).card : ℝ) / M) ^ (1 - δ) * (((cset (C0 ∪ B)).card : ℝ) / (cset C0).card) ^ (1 - δ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
      calc ((R ∩ cset (C0 ∪ B)).card : ℝ)
          ≤ (R.card : ℝ) * (((cset (C0 ∪ B)).card : ℝ) / M) ^ (1 - δ) := hns
        _ = ((R.card : ℝ) * (((cset C0).card : ℝ) / M) ^ (1 - δ)) *
              (((cset (C0 ∪ B)).card : ℝ) / (cset C0).card) ^ (1 - δ) := by rw [hsplit]; ring
        _ ≤ (P.card : ℝ) * (((cset (C0 ∪ B)).card : ℝ) / (cset C0).card) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right hviol (Real.rpow_nonneg (by positivity) _)
  have hPsub : P ⊆ R := Finset.inter_subset_left
  clear_value σ0 P V M
  have hss : R \ P ⊂ R := Finset.sdiff_ssubset hPsub (⟨π0, hπ0P⟩ : P.Nonempty)
  obtain ⟨c', hc1, hc2, hc3⟩ := ih (R \ P) hss
  refine ⟨fun π => if π ∈ P then some σ0 else c' π, ?_, ?_, ?_⟩
  · intro π hπ σ h
    by_cases hπP : π ∈ P
    · simp only [hπP, if_true, Option.some.injEq] at h
      subst h
      exact ⟨by rw [hext0]; exact (Finset.mem_inter.1 (by rw [← hP]; exact hπP)).2, hsize⟩
    · simp only [hπP, if_false] at h
      exact hc1 π (Finset.mem_sdiff.2 ⟨hπ, hπP⟩) σ h
  · intro σ
    have hsplit : (R.filter fun π => (if π ∈ P then some σ0 else c' π) = some σ) =
        (P.filter fun _ => σ0 = σ) ∪ ((R \ P).filter fun π => c' π = some σ) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      by_cases hπP : π ∈ P
      · simp only [hπP, if_true, Option.some.injEq, true_and, not_true_eq_false, and_false,
          false_and, or_false]
        exact ⟨fun h => h.2, fun h => ⟨hPsub hπP, h⟩⟩
      · simp only [hπP, if_false, false_and, not_false_eq_true, and_true, false_or]
    rw [hsplit]
    apply dense_union
    · by_cases hs : σ0 = σ
      · subst hs; simpa using hdense
      · have : (P.filter fun _ => σ0 = σ) = ∅ := by simp [hs]
        rw [this]; exact dense_empty δ σ
    · exact hc2 σ
    · rw [Finset.disjoint_left]
      intro π h1 h2
      exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
  · have : (R.filter fun π => (if π ∈ P then some σ0 else c' π) = none) =
        ((R \ P).filter fun π => c' π = none) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      by_cases hπP : π ∈ P
      · simp [hπP]
      · simp [hπP]
    rw [this]; exact hc3

def emptyLabel (N : ℕ) : PartialLabel N := ⟨fun _ => none, by intro i j y hi; simp at hi⟩

theorem emptyLabel_size : (emptyLabel N).size = 0 := by
  classical
  unfold PartialLabel.size emptyLabel
  simp

theorem extSet_emptyLabel : extSet (emptyLabel N) = Finset.univ := by
  classical
  ext π
  unfold extSet emptyLabel Extends
  simp

theorem accept_mem {Input : Type} (A : RandomQuery (Bool × Fin N) (Fin N) Input) (O : Bool × Fin N → Fin N)
    (z : Input) : 0 ≤ A.accept O z ∧ A.accept O z ≤ 1 := by
  classical
  unfold RandomQuery.accept
  have h2 : (0 : ℝ) < 2 ^ A.coins := by positivity
  constructor
  · positivity
  · rw [div_le_one h2]
    have := Finset.card_filter_le (Finset.univ : Finset (Bits A.coins))
      (fun r => (A.tree z r).run O = true)
    have h3 : ((Finset.univ : Finset (Bits A.coins)).card : ℝ) = 2 ^ A.coins := by simp
    rw [← h3]; exact_mod_cast this

theorem extMean_mem (σ : PartialLabel N) (g : Equiv.Perm (Fin N) → ℝ) (hg : ∀ π, 0 ≤ g π ∧ g π ≤ 1) :
    0 ≤ extensionMean σ g ∧ extensionMean σ g ≤ 1 := by
  classical
  rw [extensionMean_eq]
  by_cases he : (extSet σ).card = 0
  · simp [he]
  have hpos : (0 : ℝ) < (extSet σ).card := by exact_mod_cast Nat.pos_of_ne_zero he
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun π _ => (hg π).1) hpos.le
  · rw [div_le_one hpos]
    calc ∑ π ∈ extSet σ, g π ≤ ∑ _π ∈ extSet σ, (1 : ℝ) := Finset.sum_le_sum fun π _ => (hg π).2
      _ = (extSet σ).card := by simp

theorem slice (t : ℕ) (hN : 1 ≤ N) (W : Finset (Equiv.Perm (Fin N))) (γ : ℝ) (hγ : 0 < γ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (H : ∀ k : ℕ, k ≤ N → δ * Real.log (N.descFactorial k) <
      Real.log (N.factorial / (γ * W.card)) → k ≤ t) :
    ∃ ω : PartialLabel N → ℝ, (∀ σ, 0 ≤ ω σ) ∧ (∑ σ, ω σ = 1) ∧ (∀ σ, ω σ ≠ 0 → σ.size ≤ t) ∧
      ∀ (q : ℕ) {Input : Type} (A : RandomQuery (Bool × Fin N) (Fin N) Input), A.budget q →
        ∀ z : Input,
        |(∑ π ∈ W, A.accept (permutationAnswer π) z) -
            W.card * ∑ σ, ω σ * extensionMean σ (fun π => A.accept (permutationAnswer π) z)| ≤
          W.card * ((1 - (N : ℝ) ^ (-((q : ℝ) * δ))) + γ) := by
  classical
  by_cases hWe : W = ∅
  · refine ⟨fun σ => if σ = emptyLabel N then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro σ; dsimp only; split_ifs <;> norm_num
    · simp
    · intro σ h
      by_cases hσ : σ = emptyLabel N
      · rw [hσ, emptyLabel_size]; exact Nat.zero_le _
      · simp [hσ] at h
    · intro q Input A hA z
      subst hWe; simp
  have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.2 hWe
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.2 hWne
  have hθ : 0 < γ * W.card := mul_pos hγ hWpos
  obtain ⟨c, hc1, hc2, hc3⟩ := decomp δ hδ (γ * W.card) hθ t H W
  set F : PartialLabel N → Finset (Equiv.Perm (Fin N)) := fun σ => W.filter fun π => c π = some σ
    with hFdef
  set Lft := W.filter fun π => c π = none with hLft
  set e0 := emptyLabel N
  have hcard : (W.card : ℝ) = Lft.card + ∑ σ, ((F σ).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := W) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Fintype.sum_option] at this
    exact_mod_cast this
  refine ⟨fun σ => (((F σ).card : ℝ) + if σ = e0 then (Lft.card : ℝ) else 0) / W.card,
    ?_, ?_, ?_, ?_⟩
  · intro σ; positivity
  · rw [← Finset.sum_div, Finset.sum_add_distrib, div_eq_one_iff_eq hWpos.ne']
    rw [hcard]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · intro σ h
    by_cases hσ : σ = e0
    · rw [hσ, emptyLabel_size]; exact Nat.zero_le _
    · simp only [hσ, if_false, add_zero] at h
      have : (F σ).Nonempty := by
        apply Finset.card_pos.1
        by_contra h0
        push Not at h0
        apply h
        rw [Nat.le_zero.1 h0]; simp
      obtain ⟨π, hπ⟩ := this
      rw [hFdef, Finset.mem_filter] at hπ
      exact (hc1 π hπ.1 σ hπ.2).2
  · intro q Input A hA z
    set g := fun π => A.accept (permutationAnswer π) z with hg
    have hg01 : ∀ π, 0 ≤ g π ∧ g π ≤ 1 := fun π => accept_mem A _ z
    set κ := (N : ℝ) ^ (-((q : ℝ) * δ)) with hκ
    have hsumW : ∑ π ∈ W, g π = ∑ π ∈ Lft, g π + ∑ σ, ∑ π ∈ F σ, g π := by
      rw [← Finset.sum_fiberwise W c g, Fintype.sum_option]
    have hsumω : (W.card : ℝ) * ∑ σ, ((((F σ).card : ℝ) + if σ = e0 then (Lft.card : ℝ) else 0) /
          W.card) * extensionMean σ g =
        ∑ σ, ((F σ).card : ℝ) * extensionMean σ g + Lft.card * extensionMean e0 g := by
      rw [Finset.mul_sum]
      have : ∀ σ, (W.card : ℝ) * (((((F σ).card : ℝ) + if σ = e0 then (Lft.card : ℝ) else 0) /
          W.card) * extensionMean σ g) =
          ((F σ).card : ℝ) * extensionMean σ g + (if σ = e0 then (Lft.card : ℝ) * extensionMean σ g else 0) := by
        intro σ
        split_ifs <;> (field_simp; try ring)
      rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsumW, hsumω]
    have hpiece : ∀ σ, |∑ π ∈ F σ, g π - ((F σ).card : ℝ) * extensionMean σ g| ≤
        ((F σ).card : ℝ) * (1 - κ) := by
      intro σ
      apply piece_bound σ (F σ) _ δ hδ (hc2 σ) q A hA z hN
      intro π hπ
      rw [hFdef, Finset.mem_filter] at hπ
      exact (hc1 π hπ.1 σ hπ.2).1
    have hleft : |∑ π ∈ Lft, g π - (Lft.card : ℝ) * extensionMean e0 g| ≤ Lft.card := by
      have h1 : 0 ≤ ∑ π ∈ Lft, g π := Finset.sum_nonneg fun π _ => (hg01 π).1
      have h2 : ∑ π ∈ Lft, g π ≤ Lft.card := by
        calc ∑ π ∈ Lft, g π ≤ ∑ _π ∈ Lft, (1 : ℝ) := Finset.sum_le_sum fun π _ => (hg01 π).2
          _ = Lft.card := by simp
      have hm := extMean_mem e0 g hg01
      have h3 : (0 : ℝ) ≤ Lft.card := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> nlinarith [hm.1, hm.2]
    have hκ1 : 0 ≤ 1 - κ := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1
        (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; nlinarith)
      linarith
    have hsplit : ∑ π ∈ Lft, g π + ∑ σ, ∑ π ∈ F σ, g π -
        (∑ σ, ((F σ).card : ℝ) * extensionMean σ g + Lft.card * extensionMean e0 g) =
        (∑ σ, (∑ π ∈ F σ, g π - ((F σ).card : ℝ) * extensionMean σ g)) +
          (∑ π ∈ Lft, g π - (Lft.card : ℝ) * extensionMean e0 g) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hLθ : (Lft.card : ℝ) ≤ W.card * γ := by linarith [hc3]
    calc |(∑ σ, (∑ π ∈ F σ, g π - ((F σ).card : ℝ) * extensionMean σ g)) +
          (∑ π ∈ Lft, g π - (Lft.card : ℝ) * extensionMean e0 g)|
        ≤ |∑ σ, (∑ π ∈ F σ, g π - ((F σ).card : ℝ) * extensionMean σ g)| +
          |∑ π ∈ Lft, g π - (Lft.card : ℝ) * extensionMean e0 g| := abs_add_le _ _
      _ ≤ ∑ σ, ((F σ).card : ℝ) * (1 - κ) + Lft.card :=
          add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hpiece σ)) hleft
      _ = (W.card - Lft.card) * (1 - κ) + Lft.card := by rw [← Finset.sum_mul, hcard]; ring
      _ ≤ W.card * ((1 - κ) + γ) := by
          have : (0 : ℝ) ≤ Lft.card := Nat.cast_nonneg _
          nlinarith

theorem descFact_mono (N a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    N.descFactorial a ≤ N.descFactorial b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [Nat.descFactorial_succ]
    calc N.descFactorial a ≤ N.descFactorial b := ih (by omega)
      _ ≤ (N - b) * N.descFactorial b := Nat.le_mul_of_pos_left _ (by omega)

theorem descFact_sq (N k : ℕ) (hk : k ≤ N) : N ^ k ≤ (N.descFactorial k) ^ 2 := by
  rw [Nat.descFactorial_eq_prod_range, sq]
  nth_rewrite 2 [← Finset.prod_range_reflect]
  rw [← Finset.prod_mul_distrib]
  rw [show N ^ k = ∏ _i ∈ Finset.range k, N by simp]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  rw [Finset.mem_range] at hi
  obtain ⟨a, ha⟩ : ∃ a, a + 1 + i = N := ⟨N - i - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, j + i + 1 = k := ⟨k - i - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b + 1 + j = N := ⟨N - j - 1, by omega⟩
  have e1 : N - i = a + 1 := by omega
  have e2 : N - (k - 1 - i) = b + 1 := by omega
  rw [e1, e2]
  nlinarith [Nat.zero_le (a * b)]

noncomputable def deltaOf (N t : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  if t + 1 ≤ N then Real.log (N.factorial / (γ * n)) / Real.log (N.descFactorial (t + 1)) else 0

theorem logS_pos (N t : ℕ) (hN : 2 ≤ N) (h : t + 1 ≤ N) : 0 < Real.log (N.descFactorial (t + 1)) := by
  apply Real.log_pos
  have := descFact_mono N 1 (t + 1) (by omega) h
  rw [Nat.descFactorial_one] at this
  exact_mod_cast (show 1 < N.descFactorial (t + 1) by omega)

theorem logL_nonneg (N : ℕ) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) (hn : (n : ℝ) ≤ N.factorial) :
    0 ≤ Real.log (N.factorial / (γ * n)) := by
  by_cases h0 : n = 0
  · simp [h0]
  · apply Real.log_nonneg
    have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [le_div_iff₀ (mul_pos hγ hpos), one_mul]
    nlinarith

theorem deltaOf_nonneg (N t : ℕ) (hN : 2 ≤ N) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ)
    (hn : (n : ℝ) ≤ N.factorial) : 0 ≤ deltaOf N t γ n := by
  unfold deltaOf
  split_ifs with h
  · exact div_nonneg (logL_nonneg N γ hγ hγ1 n hn) (logS_pos N t hN h).le
  · exact le_rfl

theorem deltaOf_H (N t : ℕ) (hN : 2 ≤ N) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ)
    (hn : (n : ℝ) ≤ N.factorial) :
    ∀ k : ℕ, k ≤ N → deltaOf N t γ n * Real.log (N.descFactorial k) <
      Real.log (N.factorial / (γ * n)) → k ≤ t := by
  intro k hk hlt
  by_cases h : t + 1 ≤ N
  · by_contra hkt
    push Not at hkt
    have hmono := descFact_mono N (t + 1) k (by omega) hk
    have hpos : 0 < N.descFactorial (t + 1) := Nat.descFactorial_pos.2 h
    have hlog : Real.log (N.descFactorial (t + 1)) ≤ Real.log (N.descFactorial k) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmono)
    have h1 := mul_le_mul_of_nonneg_left hlog (deltaOf_nonneg N t hN γ hγ hγ1 n hn)
    have hδS : deltaOf N t γ n * Real.log (N.descFactorial (t + 1)) = Real.log (N.factorial / (γ * n)) := by
      unfold deltaOf
      rw [if_pos h]
      exact div_mul_cancel₀ _ (logS_pos N t hN h).ne'
    linarith
  · omega

theorem deltaOf_claim (N t q : ℕ) (hN : 2 ≤ N) (ht : 1 ≤ t) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ)
    (hn : (n : ℝ) ≤ N.factorial) :
    (n : ℝ) * (1 - (N : ℝ) ^ (-((q : ℝ) * deltaOf N t γ n))) ≤
      (2 * q / t) * ((n : ℝ) * Real.log (1 / γ) + (n : ℝ) * Real.log (N.factorial / n)) := by
  by_cases h0 : n = 0
  · simp [h0]
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hMpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  set L := Real.log (N.factorial / (γ * n)) with hL
  have hL0 : 0 ≤ L := logL_nonneg N γ hγ hγ1 n hn
  have hLz : L = Real.log (1 / γ) + Real.log (N.factorial / n) := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hqt : (0 : ℝ) ≤ 2 * q / t := by positivity
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  set δ := deltaOf N t γ n with hδ
  have hκ : 1 - (N : ℝ) ^ (-((q : ℝ) * δ)) ≤ q * δ * Real.log N := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have := Real.add_one_le_exp (Real.log N * -((q : ℝ) * δ))
    nlinarith
  rw [← mul_add, ← hLz]
  by_cases h : t + 1 ≤ N
  · have hδz : δ = L / Real.log (N.descFactorial (t + 1)) := by
      rw [hδ]; unfold deltaOf; rw [if_pos h]
    set S := Real.log (N.descFactorial (t + 1)) with hS
    have hSge : ((t : ℝ) + 1) * Real.log N ≤ 2 * S := by
      have hsq := descFact_sq N (t + 1) h
      have hpos' : 0 < N ^ (t + 1) := by positivity
      have := Real.log_le_log (by exact_mod_cast hpos') (show ((N ^ (t + 1) : ℕ) : ℝ) ≤
        ((N.descFactorial (t + 1) ^ 2 : ℕ) : ℝ) by exact_mod_cast hsq)
      push_cast at this
      rw [Real.log_pow, Real.log_pow] at this
      rw [hS]; push_cast at this ⊢; linarith
    have hSp : 0 < S := logS_pos N t hN h
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    have hb1 : δ * Real.log N ≤ 2 * L / t := by
      rw [hδz, div_mul_eq_mul_div, div_le_div_iff₀ hSp htpos]
      have hlogN : 0 < Real.log N := Real.log_pos hN1
      have h3 : (t : ℝ) * Real.log N ≤ 2 * S := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hL0]
    have hb2 : 1 - (N : ℝ) ^ (-((q : ℝ) * δ)) ≤ (2 * q / t) * L := by
      calc 1 - (N : ℝ) ^ (-((q : ℝ) * δ)) ≤ q * δ * Real.log N := hκ
        _ = q * (δ * Real.log N) := by ring
        _ ≤ q * (2 * L / t) := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg q)
        _ = (2 * q / t) * L := by ring
    calc (n : ℝ) * (1 - (N : ℝ) ^ (-((q : ℝ) * δ))) ≤ (n : ℝ) * ((2 * q / t) * L) :=
          mul_le_mul_of_nonneg_left hb2 hpos.le
      _ = (2 * q / t) * ((n : ℝ) * L) := by ring
  · have hδz : δ = 0 := by rw [hδ]; unfold deltaOf; rw [if_neg h]
    rw [hδz, mul_zero, neg_zero, Real.rpow_zero, sub_self, mul_zero]
    exact mul_nonneg hqt (mul_nonneg hpos.le hL0)

theorem entropy_bound (p : ℕ) (M : ℝ) (hM : 0 < M) (n : Bits p → ℕ)
    (hsum : ∑ z, (n z : ℝ) = M) :
    ∑ z, (n z : ℝ) * Real.log (M / n z) ≤ M * (p * Real.log 2) := by
  have hz : ∀ z, (n z : ℝ) * Real.log (M / n z) ≤
      (n z : ℝ) * (p * Real.log 2) + M / 2 ^ p - n z := by
    intro z
    by_cases h0 : n z = 0
    · simp only [h0, Nat.cast_zero, zero_mul, sub_zero, zero_add]; positivity
    have hpos : (0 : ℝ) < n z := by exact_mod_cast Nat.pos_of_ne_zero h0
    have h2p : (0 : ℝ) < 2 ^ p := by positivity
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < M / ((n z : ℝ) * 2 ^ p) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hlog
    rw [Real.log_div (by positivity) (by positivity)]
    have : (n z : ℝ) * (M / ((n z : ℝ) * 2 ^ p) - 1) = M / 2 ^ p - n z := by field_simp
    nlinarith
  calc ∑ z, (n z : ℝ) * Real.log (M / n z)
      ≤ ∑ z, ((n z : ℝ) * (p * Real.log 2) + M / 2 ^ p - n z) := Finset.sum_le_sum fun z _ => hz z
    _ = M * (p * Real.log 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
        simp only [Finset.sum_const, Finset.card_univ]
        rw [show Fintype.card (Bits p) = 2 ^ p by simp, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem final_arith (p t q : ℕ) (ht : 1 ≤ t) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (M E X : ℝ)
    (hM : 0 < M) (hE : E ≤ M * (p * Real.log 2))
    (hX : X ≤ (2 * q / t) * (M * Real.log (1 / γ) + E) + γ * M) :
    X ≤ (2 * ((p : ℝ) + Real.logb 2 (1 / γ)) * q / t + γ) * M := by
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb : 0 ≤ Real.logb 2 (1 / γ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hγ]; linarith)
  have hconv : Real.log (1 / γ) + p * Real.log 2 ≤ (p : ℝ) + Real.logb 2 (1 / γ) := by
    have : Real.log (1 / γ) = Real.logb 2 (1 / γ) * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀ _ hlog2p.ne']
    rw [this]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  have hqt : (0 : ℝ) ≤ 2 * q / t := by positivity
  calc X ≤ (2 * q / t) * (M * Real.log (1 / γ) + E) + γ * M := hX
    _ ≤ (2 * q / t) * (M * Real.log (1 / γ) + M * (p * Real.log 2)) + γ * M := by gcongr
    _ = (2 * q / t) * (Real.log (1 / γ) + p * Real.log 2) * M + γ * M := by ring
    _ ≤ (2 * q / t) * ((p : ℝ) + Real.logb 2 (1 / γ)) * M + γ * M := by gcongr
    _ = (2 * ((p : ℝ) + Real.logb 2 (1 / γ)) * q / t + γ) * M := by ring

theorem main_general (N p t : ℕ) (hN : 2 ≤ N) (ht : 1 ≤ t) (w : Equiv.Perm (Fin N) → Bits p)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ D : Bits p → PMF (PartialLabel N),
      (∀ input σ, (D input) σ ≠ 0 → σ.size ≤ t) ∧
      ∀ (q : ℕ) (A : RandomQuery (Bool × Fin N) (Fin N) (Bits p)), A.budget q →
        |permMean (fun π => A.accept (permutationAnswer π) (w π)) -
          resampledMean w D (fun π input => A.accept (permutationAnswer π) input)| ≤
            2 * ((p : ℝ) + Real.logb 2 (1 / γ)) * q / t + γ := by
  classical
  have hMpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hWM : ∀ z, (((Finset.univ.filter fun π => w π = z).card : ℕ) : ℝ) ≤ N.factorial := by
    intro z
    have := Finset.card_le_card (Finset.subset_univ (Finset.univ.filter fun π => w π = z))
    rw [card_perm_eq] at this
    exact_mod_cast this
  choose ω hω0 hω1 hωs hωa using fun z => slice t (by omega) (Finset.univ.filter fun π => w π = z)
    γ hγ (deltaOf N t γ (Finset.univ.filter fun π => w π = z).card)
    (deltaOf_nonneg N t hN γ hγ hγ1 _ (hWM z)) (deltaOf_H N t hN γ hγ hγ1 _ (hWM z))
  have hPMF : ∀ z, ∑ σ, ENNReal.ofReal (ω z σ) = 1 := by
    intro z
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => hω0 z σ), hω1 z, ENNReal.ofReal_one]
  refine ⟨fun z => PMF.ofFintype (fun σ => ENNReal.ofReal (ω z σ)) (hPMF z), ?_, ?_⟩
  · intro z σ h
    apply hωs z σ
    intro h0
    apply h
    rw [PMF.ofFintype_apply, h0, ENNReal.ofReal_zero]
  intro q A hA
  have hD : ∀ z σ, ((PMF.ofFintype (fun σ => ENNReal.ofReal (ω z σ)) (hPMF z)) σ).toReal = ω z σ := by
    intro z σ
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hω0 z σ)]
  generalize hW : (fun z => Finset.univ.filter fun π => w π = z) = W at hωa hWM
  have hWz : ∀ z, (Finset.univ.filter fun π => w π = z) = W z := fun z => by rw [← hW]
  simp only [hWz] at hωa hWM
  have hres : resampledMean w (fun z => PMF.ofFintype (fun σ => ENNReal.ofReal (ω z σ)) (hPMF z))
      (fun π input => A.accept (permutationAnswer π) input) =
      (∑ π, (fun z => ∑ σ, ω z σ *
        extensionMean σ (fun π' => A.accept (permutationAnswer π') z)) (w π)) / (N.factorial : ℝ) := by
    unfold resampledMean permMean
    rw [Fintype.card_perm, Fintype.card_fin]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    simp only [hD]
  set Ω := (fun z => ∑ σ, ω z σ *
        extensionMean σ (fun π' => A.accept (permutationAnswer π') z)) with hΩ
  have hpm : permMean (fun π => A.accept (permutationAnswer π) (w π)) =
      (∑ π, A.accept (permutationAnswer π) (w π)) / (N.factorial : ℝ) := by
    unfold permMean
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hres, hpm, ← sub_div]
  have hfib : ∑ π, A.accept (permutationAnswer π) (w π) - ∑ π, Ω (w π) =
      ∑ z, ((∑ π ∈ W z, A.accept (permutationAnswer π) z) - (W z).card * Ω z) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_fiberwise Finset.univ w]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_sub_distrib, hWz]
    have h1 : ∑ π ∈ W z, A.accept (permutationAnswer π) (w π) =
        ∑ π ∈ W z, A.accept (permutationAnswer π) z := by
      apply Finset.sum_congr rfl
      intro π hπ
      rw [← hWz, Finset.mem_filter] at hπ
      rw [hπ.2]
    have h2 : ∑ π ∈ W z, Ω (w π) = (W z).card * Ω z := by
      rw [Finset.sum_congr rfl (fun π hπ => show Ω (w π) = Ω z by
        rw [← hWz, Finset.mem_filter] at hπ; rw [hπ.2])]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
  rw [hfib, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
  have hsumW : ∑ z, ((W z).card : ℝ) = N.factorial := by
    have := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
    simp only [hWz] at this
    exact_mod_cast this.symm
  apply final_arith p t q ht γ hγ hγ1 _ _ _ hMpos
    (entropy_bound p _ hMpos (fun z => (W z).card) hsumW)
  calc |∑ z, ((∑ π ∈ W z, A.accept (permutationAnswer π) z) - (W z).card * Ω z)|
      ≤ ∑ z, |(∑ π ∈ W z, A.accept (permutationAnswer π) z) - (W z).card * Ω z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, ((W z).card : ℝ) * ((1 - (N : ℝ) ^ (-((q : ℝ) * deltaOf N t γ (W z).card))) + γ) :=
        Finset.sum_le_sum fun z _ => by simp only [hΩ]; exact hωa z q A hA z
    _ = ∑ z, ((W z).card : ℝ) * (1 - (N : ℝ) ^ (-((q : ℝ) * deltaOf N t γ (W z).card))) +
          γ * N.factorial := by
        rw [← hsumW, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro z _; ring
    _ ≤ ∑ z, (2 * q / t) * (((W z).card : ℝ) * Real.log (1 / γ) +
          ((W z).card : ℝ) * Real.log (N.factorial / (W z).card)) + γ * N.factorial := by
        exact add_le_add_left (Finset.sum_le_sum fun z _ => deltaOf_claim N t q hN ht γ hγ hγ1 _ (hWM z)) _
    _ = (2 * q / t) * (N.factorial * Real.log (1 / γ) +
          ∑ z, ((W z).card : ℝ) * Real.log (N.factorial / (W z).card)) + γ * N.factorial := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsumW]

end SignFreeOracle.Separation.PresAux

theorem solution (m p t : ℕ) (hm : 16 ≤ 2 ^ m) (ht : 1 ≤ t)
    (w : Equiv.Perm (Fin (2 ^ m)) → QAlgorithms.Complexity.Bits p) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ D : QAlgorithms.Complexity.Bits p → PMF (SignFreeOracle.Separation.PartialLabel (2 ^ m)),
      SignFreeOracle.Separation.PresamplingGood w γ t D :=
  SignFreeOracle.Separation.PresAux.main_general (2 ^ m) p t (by omega) ht w γ hγ hγ1
