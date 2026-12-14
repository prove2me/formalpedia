-- Prove2me | solution 1 for WalledBrauer.Center.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:57:02.643754+00:00
-- url     : https://prove2.me/submissions/e7b1142c-5588-4977-ba51-17f2767c2a6b

import Mathlib
import Definitions.hex_d5.hex_77.Def_WalledBrauer_Center_Setting

open WalledBrauer.Center WalledBrauer.Blocks MvPolynomial

namespace P2M_e0460b2f

/-- The multiset of values of a tuple. -/
noncomputable def ms {ι : Type*} [Fintype ι] (f : ι → ℂ) : Multiset ℂ := Finset.univ.val.map f

theorem QM_inj {M N : Multiset ℂ}
    (h : (M.map fun m => Polynomial.X + Polynomial.C m).prod =
      (N.map fun m => Polynomial.X + Polynomial.C m).prod) : M = N := by
  have key : ∀ L : Multiset ℂ, (L.map fun m => Polynomial.X + Polynomial.C m).prod =
      ((L.map Neg.neg).map fun a => Polynomial.X - Polynomial.C a).prod := by
    intro L
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro m _
    simp [sub_eq_add_neg]
  have := congrArg Polynomial.roots h
  rw [key, key, Polynomial.roots_multiset_prod_X_sub_C,
    Polynomial.roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this

theorem eval_QM (M : Multiset ℂ) (z : ℂ) (hz : z ≠ 0) :
    (M.map fun m => Polynomial.X + Polynomial.C m).prod.eval z =
      z ^ Multiset.card M * (M.map fun m => 1 + Polynomial.C m * Polynomial.X).prod.eval z⁻¹ := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons m M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Multiset.card_cons, ih]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_mul]
    field_simp
    ring

theorem PM_inj {M N : Multiset ℂ} (hc : Multiset.card M = Multiset.card N)
    (h : (M.map fun m => 1 + Polynomial.C m * Polynomial.X).prod =
      (N.map fun m => 1 + Polynomial.C m * Polynomial.X).prod) : M = N := by
  apply QM_inj
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
  · intro z hz
    have hz' : z ≠ 0 := hz
    simp only [Set.mem_ofPred_eq]
    rw [eval_QM M z hz', eval_QM N z hz', hc, h]
  · exact (Set.finite_singleton (0 : ℂ)).infinite_compl

theorem esymm_eq_of_psum_eq {ι : Type*} [Fintype ι] (u v : ι → ℂ)
    (h : ∀ k, ∑ x, u x ^ k = ∑ x, v x ^ k) :
    ∀ k, aeval u (esymm ι ℂ k) = aeval v (esymm ι ℂ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [esymm_zero]
    · have hu := congrArg (aeval u) (MvPolynomial.mul_esymm_eq_sum ι ℂ k)
      have hv := congrArg (aeval v) (MvPolynomial.mul_esymm_eq_sum ι ℂ k)
      simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at hu hv
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      apply mul_left_cancel₀ hk'
      rw [hu, hv]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [ih x.1 hx.2]
      congr 1
      simp [psum, h]

theorem ms_eq_of_esymm {ι : Type*} [Fintype ι] (u v : ι → ℂ)
    (h : ∀ k, aeval u (esymm ι ℂ k) = aeval v (esymm ι ℂ k)) : ms u = ms v := by
  have hc : Multiset.card (ms u) = Multiset.card (ms v) := by simp [ms]
  have he : ∀ k, (ms u).esymm k = (ms v).esymm k := by
    intro k
    rw [ms, ms, ← aeval_esymm_eq_multiset_esymm ι ℂ, ← aeval_esymm_eq_multiset_esymm ι ℂ]
    exact h k
  apply QM_inj
  rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, hc]
  simp_rw [he]

theorem ms_sum {r s : ℕ} (f : Fin r → ℂ) (g : Fin s → ℂ) :
    ms (Sum.elim f g) = ms f + ms g := by
  simp [ms, ← Finset.univ_disjSum_univ, Finset.disjSum, Multiset.disjSum]

theorem exists_perm_of_ms_eq {n : ℕ} (f g : Fin n → ℂ) (h : ms f = ms g) :
    ∃ σ : Equiv.Perm (Fin n), g ∘ σ = f := by
  have hcard : ∀ z, Fintype.card {i // f i = z} = Fintype.card {i // g i = z} := by
    intro z
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg (Multiset.count z) h
    simp only [ms, Multiset.count_map] at this
    have e1 : (Finset.univ.filter fun i => f i = z) = Finset.univ.filter fun i => z = f i := by
      ext i; simp [eq_comm]
    have e2 : (Finset.univ.filter fun i => g i = z) = Finset.univ.filter fun i => z = g i := by
      ext i; simp [eq_comm]
    rw [e1, e2]
    exact this
  exact ⟨Equiv.ofFiberEquiv (fun z => (Fintype.card_eq.mp (hcard z)).some),
    funext fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem ms_update {n : ℕ} (f : Fin n → ℂ) (i : Fin n) (z : ℂ) :
    ms (Function.update f i z) + {f i} = ms f + {z} := by
  unfold ms
  have hu : (Finset.univ : Finset (Fin n)).val = i ::ₘ (Finset.univ.erase i).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase i _),
      Finset.insert_erase (Finset.mem_univ i)]
  rw [hu, Multiset.map_cons, Multiset.map_cons, Function.update_self]
  have : (Finset.univ.erase i).val.map (Function.update f i z) =
      (Finset.univ.erase i).val.map f := by
    apply Multiset.map_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_val.mp hx))]
  rw [this, add_comm, Multiset.singleton_add, add_comm, Multiset.singleton_add, Multiset.cons_swap]

theorem ms_eq_of_count {M N : Multiset ℂ} (hc : Multiset.card M = Multiset.card N)
    (h : ∀ z, z ≠ 0 → Multiset.count z M = Multiset.count z N) : M = N := by
  have hF : M.filter (· ≠ 0) = N.filter (· ≠ 0) := by
    ext z
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with hz
    · exact h z hz
    · rfl
  have hz : ∀ L : Multiset ℂ, Multiset.countP (fun x => ¬ x ≠ 0) L = Multiset.count 0 L := by
    intro L
    rw [Multiset.count]
    apply Multiset.countP_congr rfl
    intro x _
    simp [eq_comm]
  have e1 := Multiset.card_eq_countP_add_countP (fun x : ℂ => x ≠ 0) M
  have e2 := Multiset.card_eq_countP_add_countP (fun x : ℂ => x ≠ 0) N
  rw [hz, Multiset.countP_eq_card_filter] at e1 e2
  rw [hF] at e1
  ext z
  by_cases hz0 : z = 0
  · subst hz0; omega
  · exact h z hz0

variable {r s : ℕ}

theorem eval_perm (p : MvPolynomial (Fin r ⊕ Fin s) ℂ) (hp : IsSupersymmetric p)
    (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) (a : Fin r → ℂ) (b : Fin s → ℂ) :
    eval (Sum.elim (a ∘ σ) (b ∘ τ)) p = eval (Sum.elim a b) p := by
  conv_rhs => rw [← hp.1 σ τ]
  rw [MvPolynomial.eval_rename, Sum.elim_comp_map]

theorem eval_bind₁' {σ τ : Type*} (g : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (q : MvPolynomial σ ℂ) :
    eval g (bind₁ f q) = eval (fun i => eval g (f i)) q := by
  have := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) g f q
  exact this

theorem eval_cancel_slot (p : MvPolynomial (Fin r ⊕ Fin s) ℂ) (hp : IsSupersymmetric p)
    (hr : 0 < r) (hs : 0 < s) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (ha : a ⟨r - 1, by omega⟩ = - b ⟨0, hs⟩) :
    eval (Sum.elim a b) p =
      eval (Sum.elim (Function.update a ⟨r - 1, by omega⟩ 0) (Function.update b ⟨0, hs⟩ 0)) p := by
  have hvars := hp.2 hr hs
  set i0 : Fin r := ⟨r - 1, by omega⟩ with hi0
  set j0 : Fin s := ⟨0, hs⟩ with hj0
  set q := bind₁ (cancelSubst hr hs) p with hq
  let g1 : Option (Fin r ⊕ Fin s) → ℂ := fun o => o.elim (a i0) (Sum.elim a b)
  let g0 : Option (Fin r ⊕ Fin s) → ℂ := fun o => o.elim 0 (Sum.elim a b)
  have e1 : eval g1 q = eval (Sum.elim a b) p := by
    rw [hq, eval_bind₁']
    refine congrArg (fun g => eval g p) ?_
    funext v
    rcases v with i | j
    · simp only [cancelSubst, Sum.inl.injEq, reduceCtorEq, if_false]
      by_cases hi : i = i0
      · rw [if_pos hi]; simp [g1, hi]
      · rw [if_neg hi]; simp [g1]
    · simp only [cancelSubst, Sum.inr.injEq, reduceCtorEq, if_false]
      by_cases hj : j = j0
      · rw [if_pos hj]; simp [g1, hj, ha]
      · rw [if_neg hj]; simp [g1]
  have e0 : eval g0 q =
      eval (Sum.elim (Function.update a i0 0) (Function.update b j0 0)) p := by
    rw [hq, eval_bind₁']
    refine congrArg (fun g => eval g p) ?_
    funext v
    rcases v with i | j
    · simp only [cancelSubst, Sum.inl.injEq, reduceCtorEq, if_false]
      by_cases hi : i = i0
      · rw [if_pos hi]; simp [g0, hi]
      · rw [if_neg hi]; simp [g0, Function.update_of_ne hi]
    · simp only [cancelSubst, Sum.inr.injEq, reduceCtorEq, if_false]
      by_cases hj : j = j0
      · rw [if_pos hj]; simp [g0, hj]
      · rw [if_neg hj]; simp [g0, Function.update_of_ne hj]
  have e10 : eval g1 q = eval g0 q := by
    apply MvPolynomial.hom_congr_vars (f₁ := eval g1) (f₂ := eval g0)
    · ext x; simp
    · intro o ho _
      cases o with
      | none => exact absurd ho hvars
      | some v => simp [g1, g0]
    · rfl
  rw [← e1, e10, e0]

theorem eval_cancel (p : MvPolynomial (Fin r ⊕ Fin s) ℂ) (hp : IsSupersymmetric p)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (i : Fin r) (j : Fin s) (hij : a i = -b j) :
    eval (Sum.elim a b) p = eval (Sum.elim (Function.update a i 0) (Function.update b j 0)) p := by
  have hr : 0 < r := Fin.pos i
  have hs : 0 < s := Fin.pos j
  set i0 : Fin r := ⟨r - 1, by omega⟩ with hi0
  set j0 : Fin s := ⟨0, hs⟩ with hj0
  let σ : Equiv.Perm (Fin r) := Equiv.swap i0 i
  let τ : Equiv.Perm (Fin s) := Equiv.swap j0 j
  have h1 := eval_perm p hp σ τ a b
  have h2 := eval_perm p hp σ τ (Function.update a i 0) (Function.update b j 0)
  have h3 := eval_cancel_slot p hp hr hs (a ∘ σ) (b ∘ τ)
    (by simp [σ, τ, Equiv.swap_apply_left, hij, i0, j0])
  have e1 : Function.update (a ∘ σ) i0 0 = Function.update a i 0 ∘ σ := by
    rw [Function.update_comp_equiv]
    simp [σ]
  have e2 : Function.update (b ∘ τ) j0 0 = Function.update b j 0 ∘ τ := by
    rw [Function.update_comp_equiv]
    simp [τ]
  rw [← h1, h3, e1, e2, h2]

theorem powerSum_ss (k : ℕ) : IsSupersymmetric (powerSum (r := r) (s := s) k) := by
  refine ⟨fun σ τ => ?_, fun hr hs => ?_⟩
  · simp only [powerSum, map_add, map_mul, map_sum, map_pow, rename_X, Sum.map_inl,
      Sum.map_inr, map_neg, map_one]
    congr 1
    · exact Equiv.sum_comp σ (fun i => (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin s) ℂ) ^ k)
    · congr 1
      exact Equiv.sum_comp τ (fun j => (X (Sum.inr j) : MvPolynomial (Fin r ⊕ Fin s) ℂ) ^ k)
  · set i0 : Fin r := ⟨r - 1, by omega⟩ with hi0
    set j0 : Fin s := ⟨0, hs⟩ with hj0
    have hA : ∀ i : Fin r, cancelSubst hr hs (Sum.inl i) =
        if i = i0 then X none else X (some (Sum.inl i)) := by
      intro i
      simp only [cancelSubst, Sum.inl.injEq, reduceCtorEq, if_false]
      rfl
    have hB : ∀ j : Fin s, cancelSubst hr hs (Sum.inr j) =
        if j = j0 then -X none else X (some (Sum.inr j)) := by
      intro j
      simp only [cancelSubst, Sum.inr.injEq, reduceCtorEq, if_false]
      rfl
    have hodd : (-1 : MvPolynomial (Option (Fin r ⊕ Fin s)) ℂ) ^ (k + 1) * (-X none) ^ k =
        -(X none ^ k) := by
      rw [neg_pow (X none : MvPolynomial (Option (Fin r ⊕ Fin s)) ℂ) k, ← mul_assoc, ← pow_add,
        Odd.neg_one_pow ⟨k, by ring⟩, neg_one_mul]
    have hq : bind₁ (cancelSubst hr hs) (powerSum k) =
        rename some (∑ i ∈ Finset.univ.erase i0,
            (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin s) ℂ) ^ k +
          (-1) ^ (k + 1) * ∑ j ∈ Finset.univ.erase j0, X (Sum.inr j) ^ k) := by
      simp only [powerSum, map_add, map_mul, map_sum, map_pow, bind₁_X_right, map_neg, map_one,
        rename_X, hA, hB]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      rw [if_pos rfl, if_pos rfl]
      have s1 : ∑ x ∈ Finset.univ.erase i0,
          (if x = i0 then (X none : MvPolynomial (Option (Fin r ⊕ Fin s)) ℂ)
            else X (some (Sum.inl x))) ^ k =
          ∑ x ∈ Finset.univ.erase i0, (X (some (Sum.inl x)) : MvPolynomial _ ℂ) ^ k :=
        Finset.sum_congr rfl (fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)])
      have s2 : ∑ x ∈ Finset.univ.erase j0,
          (if x = j0 then -(X none : MvPolynomial (Option (Fin r ⊕ Fin s)) ℂ)
            else X (some (Sum.inr x))) ^ k =
          ∑ x ∈ Finset.univ.erase j0, (X (some (Sum.inr x)) : MvPolynomial _ ℂ) ^ k :=
        Finset.sum_congr rfl (fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)])
      rw [s1, s2]
      linear_combination hodd
    rw [hq]
    intro hmem
    have := MvPolynomial.vars_rename some _ hmem
    simp at this


/-- `(a, b)` has no cancelling pair `a i = - b j` with a nonzero value. -/
def Red {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) : Prop := ∀ i j, a i = -b j → a i = 0

theorem reduce {r s : ℕ} (p : MvPolynomial (Fin r ⊕ Fin s) ℂ) (hp : IsSupersymmetric p) :
    ∀ (N : ℕ) (a : Fin r → ℂ) (b : Fin s → ℂ),
      (Finset.univ.filter (fun i => a i ≠ 0)).card ≤ N →
      ∃ (a' : Fin r → ℂ) (b' : Fin s → ℂ), Red a' b' ∧
        eval (Sum.elim a b) p = eval (Sum.elim a' b') p ∧
        ms a' + ms (fun j => -b j) = ms a + ms (fun j => -b' j) := by
  intro N
  induction N with
  | zero =>
    intro a b h
    refine ⟨a, b, ?_, rfl, rfl⟩
    intro i j _
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun i => a i ≠ 0) := by simp [hne]
    have := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ N ih =>
    intro a b h
    by_cases hred : Red a b
    · exact ⟨a, b, hred, rfl, rfl⟩
    · simp only [Red, not_forall] at hred
      obtain ⟨i, j, hij, hne⟩ := hred
      have hcard : (Finset.univ.filter (fun k => Function.update a i 0 k ≠ 0)).card ≤ N := by
        have hsub : Finset.univ.filter (fun k => Function.update a i 0 k ≠ 0) ⊂
            Finset.univ.filter (fun k => a k ≠ 0) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i, by simp [hne], by simp⟩
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            by_cases hki : k = i
            · subst hki; simp at hk
            · rwa [Function.update_of_ne hki] at hk
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨a', b', hred', heval, hms⟩ := ih (Function.update a i 0) (Function.update b j 0) hcard
      refine ⟨a', b', hred', ?_, ?_⟩
      · rw [eval_cancel p hp a b i j hij, heval]
      · have U1 : ms (Function.update a i 0) + {a i} = ms a + {0} := ms_update a i 0
        have hnb : (fun k => -Function.update b j 0 k) = Function.update (fun k => -b k) j 0 := by
          funext k
          by_cases hk : k = j
          · subst hk; simp
          · simp [Function.update_of_ne hk]
        have U2 : ms (fun k => -Function.update b j 0 k) + {a i} = ms (fun k => -b k) + {0} := by
          rw [hnb]
          have := ms_update (fun k => -b k) j 0
          rw [← hij] at this
          exact this
        apply add_right_cancel (b := ({0} : Multiset ℂ))
        calc ms a' + ms (fun j => -b j) + {0} = ms a' + (ms (fun j => -b j) + {0}) := by
              rw [add_assoc]
          _ = ms a' + (ms (fun k => -Function.update b j 0 k) + {a i}) := by rw [U2]
          _ = (ms a' + ms (fun k => -Function.update b j 0 k)) + {a i} := by rw [add_assoc]
          _ = (ms (Function.update a i 0) + ms (fun k => -b' k)) + {a i} := by rw [hms]
          _ = (ms (Function.update a i 0) + {a i}) + ms (fun k => -b' k) := by abel
          _ = (ms a + {0}) + ms (fun k => -b' k) := by rw [U1]
          _ = ms a + ms (fun j => -b' j) + {0} := by abel

theorem red_eq {r s : ℕ} {a c : Fin r → ℂ} {b d : Fin s → ℂ} (hab : Red a b) (hcd : Red c d)
    (h : ms a + ms (fun j => -d j) = ms c + ms (fun j => -b j)) :
    ms a = ms c ∧ ms (fun j => -b j) = ms (fun j => -d j) := by
  have hnz : ∀ z, z ≠ 0 → Multiset.count z (ms a) = Multiset.count z (ms c) ∧
      Multiset.count z (ms (fun j => -b j)) = Multiset.count z (ms (fun j => -d j)) := by
    intro z hz
    have h1 := congrArg (Multiset.count z) h
    rw [Multiset.count_add, Multiset.count_add] at h1
    have h2 : Multiset.count z (ms a) = 0 ∨ Multiset.count z (ms (fun j => -b j)) = 0 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨hA, hB⟩ := hcon
      rw [Multiset.count_ne_zero] at hA hB
      simp only [ms, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hA hB
      obtain ⟨i, hi⟩ := hA
      obtain ⟨j, hj⟩ := hB
      have := hab i j (by rw [hi, hj])
      rw [hi] at this
      exact hz this
    have h3 : Multiset.count z (ms c) = 0 ∨ Multiset.count z (ms (fun j => -d j)) = 0 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨hA, hB⟩ := hcon
      rw [Multiset.count_ne_zero] at hA hB
      simp only [ms, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hA hB
      obtain ⟨i, hi⟩ := hA
      obtain ⟨j, hj⟩ := hB
      have := hcd i j (by rw [hi, hj])
      rw [hi] at this
      exact hz this
    omega
  constructor
  · exact ms_eq_of_count (by simp [ms]) (fun z hz => (hnz z hz).1)
  · exact ms_eq_of_count (by simp [ms]) (fun z hz => (hnz z hz).2)

end P2M_e0460b2f

open P2M_e0460b2f

theorem solution (r s : ℕ) (a c : Fin r → ℂ) (b d : Fin s → ℂ) :
    (∀ p : MvPolynomial (Fin r ⊕ Fin s) ℂ, IsSupersymmetric p →
        eval (Sum.elim a b) p = eval (Sum.elim c d) p) ↔
      (∏ i, (1 + Polynomial.C (a i) * Polynomial.X)) * (∏ j, (1 - Polynomial.C (d j) * Polynomial.X)) =
        (∏ i, (1 + Polynomial.C (c i) * Polynomial.X)) *
          (∏ j, (1 - Polynomial.C (b j) * Polynomial.X)) := by
  have hP : ∀ (f : Fin r → ℂ) (g : Fin s → ℂ),
      (∏ i, (1 + Polynomial.C (f i) * Polynomial.X)) *
          (∏ j, (1 - Polynomial.C (g j) * Polynomial.X)) =
        ((ms f + ms (fun j => -g j)).map fun m => 1 + Polynomial.C m * Polynomial.X).prod := by
    intro f g
    rw [Multiset.map_add, Multiset.prod_add, ms, ms, Multiset.map_map, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod, ← Finset.prod_eq_multiset_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp [sub_eq_add_neg]
  rw [hP, hP]
  constructor
  · intro H
    have hps : ∀ k, ∑ i, a i ^ k + (-1) ^ (k + 1) * ∑ j, b j ^ k =
        ∑ i, c i ^ k + (-1) ^ (k + 1) * ∑ j, d j ^ k := by
      intro k
      have := H (powerSum k) (powerSum_ss k)
      simpa [powerSum] using this
    have hpsum : ∀ k, ∑ x, (Sum.elim a (fun j => -d j)) x ^ k =
        ∑ x, (Sum.elim c (fun j => -b j)) x ^ k := by
      intro k
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      have e1 : ∑ j, (-d j) ^ k = (-1) ^ k * ∑ j, d j ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => neg_pow (d j) k)
      have e2 : ∑ j, (-b j) ^ k = (-1) ^ k * ∑ j, b j ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => neg_pow (b j) k)
      rw [e1, e2]
      have h := hps k
      rw [pow_succ] at h
      linear_combination h
    have hms := ms_eq_of_esymm _ _ (esymm_eq_of_psum_eq _ _ hpsum)
    rw [ms_sum, ms_sum] at hms
    rw [hms]
  · intro hpoly p hp
    have hM : ms a + ms (fun j => -d j) = ms c + ms (fun j => -b j) :=
      PM_inj (by simp [ms]) hpoly
    obtain ⟨a', b', hra, hea, hma⟩ :=
      reduce p hp r a b ((Finset.card_filter_le _ _).trans (by simp))
    obtain ⟨c', d', hrc, hec, hmc⟩ :=
      reduce p hp r c d ((Finset.card_filter_le _ _).trans (by simp))
    have key : ms a' + ms (fun j => -d' j) = ms c' + ms (fun j => -b' j) := by
      apply add_right_cancel (b := ms (fun j => -b j) + ms (fun j => -d j))
      calc ms a' + ms (fun j => -d' j) + (ms (fun j => -b j) + ms (fun j => -d j))
          = (ms a' + ms (fun j => -b j)) + ms (fun j => -d' j) + ms (fun j => -d j) := by abel
        _ = (ms a + ms (fun j => -b' j)) + ms (fun j => -d' j) + ms (fun j => -d j) := by
            rw [hma]
        _ = (ms a + ms (fun j => -d j)) + ms (fun j => -b' j) + ms (fun j => -d' j) := by abel
        _ = (ms c + ms (fun j => -b j)) + ms (fun j => -b' j) + ms (fun j => -d' j) := by
            rw [hM]
        _ = (ms c + ms (fun j => -d' j)) + ms (fun j => -b' j) + ms (fun j => -b j) := by abel
        _ = (ms c' + ms (fun j => -d j)) + ms (fun j => -b' j) + ms (fun j => -b j) := by
            rw [← hmc]
        _ = ms c' + ms (fun j => -b' j) + (ms (fun j => -b j) + ms (fun j => -d j)) := by abel
    obtain ⟨h1, h2⟩ := red_eq hra hrc key
    obtain ⟨σ, hσ⟩ := exists_perm_of_ms_eq a' c' h1
    obtain ⟨τ, hτ⟩ := exists_perm_of_ms_eq _ _ h2
    have hτ' : d' ∘ τ = b' := by
      funext j
      have := congrFun hτ j
      simp only [Function.comp_apply, neg_inj] at this
      exact this
    rw [hea, hec, ← hσ, ← hτ', eval_perm p hp σ τ c' d']

