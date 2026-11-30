-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.symmetrized_product_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:22:49.111654+00:00
-- url     : https://prove2.me/submissions/19bd19ce-6301-455a-9a71-2c6d63528321

import Definitions.hex_1a.hex_a1.Def_SharpPauliEntanglement_Exact_PauliLib2
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SPE_SY
open SharpPauliEntanglement.Exact
set_option linter.unusedSectionVars false
variable {R : Type} [Ring R] [Algebra ℂ R]
def sig {M : ℕ} (x : Fin M → R) : R :=
  ∑ π : Equiv.Perm (Fin M), (List.ofFn (fun i => x (π i))).prod
theorem sig_comp_perm {M : ℕ} (x : Fin M → R) (τ : Equiv.Perm (Fin M)) :
    sig (fun i => x (τ i)) = sig x := by
  unfold sig
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun π => by simp [Equiv.Perm.mul_apply])
theorem sig_comp_of_range {k M : ℕ} (x : Fin M → R) (g₁ g₂ : Fin k → Fin M)
    (h₁ : Function.Injective g₁) (_h₂ : Function.Injective g₂)
    (hr : ∀ z, (∃ j, g₁ j = z) ↔ (∃ j, g₂ j = z)) :
    sig (fun i => x (g₁ i)) = sig (fun i => x (g₂ i)) := by
  have hex : ∀ j, ∃ j', g₂ j' = g₁ j := fun j => (hr (g₁ j)).1 ⟨j, rfl⟩
  choose τf hτ using hex
  have hinj : Function.Injective τf := by
    intro a b hab
    apply h₁
    rw [← hτ a, ← hτ b, hab]
  have hbij : Function.Bijective τf := (Finite.injective_iff_bijective).1 hinj
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τf hbij
  have : (fun i => x (g₁ i)) = (fun i => (fun j => x (g₂ j)) (τ i)) := by
    funext i
    simp [τ, hτ]
  rw [this]
  exact sig_comp_perm (fun j => x (g₂ j)) τ
theorem sig_succ {k : ℕ} (x : Fin (k + 1) → R) :
    sig x = ∑ i, x i * sig (fun j => x (i.succAbove j)) := by
  unfold sig
  rw [← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [List.ofFn_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, List.prod_cons]
  rw [← Finset.mul_sum]
  congr 1
  have key := sig_comp_of_range x (fun j : Fin k => Equiv.swap 0 p j.succ) p.succAbove
    (by
      intro a b hab
      simpa using hab)
    (Fin.succAbove_right_injective)
    (by
      intro z
      constructor
      · rintro ⟨j, rfl⟩
        have hne : Equiv.swap 0 p j.succ ≠ p := by
          intro h
          have := congrArg (Equiv.swap 0 p) h
          rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact Fin.succ_ne_zero j this
        obtain ⟨z', hz'⟩ := Fin.exists_succAbove_eq hne
        exact ⟨z', hz'⟩
      · rintro ⟨j, rfl⟩
        have hne : Equiv.swap 0 p (p.succAbove j) ≠ 0 := by
          intro h
          have := congrArg (Equiv.swap 0 p) h
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
          exact Fin.succAbove_ne p j this
        obtain ⟨z', hz'⟩ := Fin.exists_succ_eq.2 hne
        refine ⟨z', ?_⟩
        rw [hz', Equiv.swap_apply_self])
  unfold sig at key
  exact key
theorem sig_of_commute {M : ℕ} (x : Fin M → R) (hc : ∀ a b, Commute (x a) (x b)) :
    sig x = (Nat.factorial M : ℂ) • (List.ofFn x).prod := by
  unfold sig
  have hterm : ∀ π : Equiv.Perm (Fin M),
      (List.ofFn (fun i => x (π i))).prod = (List.ofFn x).prod := by
    intro π
    apply List.Perm.prod_eq' (Equiv.Perm.ofFn_comp_perm π x)
    rw [List.pairwise_iff_get]
    intro i j _
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact hc _ _
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
def cst (l : ℕ) : ℂ := if Even l then ((l : ℂ) + 1)⁻¹ else 0
theorem cst_rec (l : ℕ) : ((l : ℂ) + 1) * cst l + (l : ℂ) * cst (l - 1) = 1 := by
  rcases l with _ | m
  · simp [cst]
  · simp only [cst, Nat.add_sub_cancel]
    have h1 : ((m : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    have h2 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    by_cases he : Even (m + 1)
    · have ho : ¬ Even m := by
        intro hm; exact (Nat.not_even_iff_odd.2 (hm.add_one)) he
      rw [if_pos he, if_neg ho]
      push_cast
      simp [h1]
    · have hm : Even m := by
        rcases Nat.even_or_odd m with h | h
        · exact h
        · exact absurd h.add_one he
      rw [if_neg he, if_pos hm]
      push_cast
      simp [h2]
theorem cst_le_third (l : ℕ) (hl : 1 ≤ l) : ‖cst l‖ ≤ 1 / 3 := by
  unfold cst
  split_ifs with he
  · have h2 : 2 ≤ l := by
      rcases he with ⟨r, hr⟩
      omega
    rw [norm_inv]
    have : ‖((l : ℂ) + 1)‖ = (l : ℝ) + 1 := by
      have : ((l : ℂ) + 1) = (((l + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      push_cast; ring
    rw [this]
    have h3 : (3 : ℝ) ≤ (l : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h2
      linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · simp
theorem prod_cons_eq {k : ℕ} (x : Fin (k + 2) → R) (c i : Fin (k + 2)) (hic : i ≠ c)
    (c' : Fin (k + 1)) (hc' : i.succAbove c' = c)
    (hcomm : ∀ a b, a ≠ c → b ≠ c → Commute (x a) (x b)) :
    x i * (List.ofFn (fun j => x (i.succAbove (c'.succAbove j)))).prod =
      (List.ofFn (fun j => x (c.succAbove j))).prod := by
  have e1 : x i * (List.ofFn (fun j => x (i.succAbove (c'.succAbove j)))).prod =
      ((i :: List.ofFn (fun j => i.succAbove (c'.succAbove j))).map x).prod := by
    simp [List.map_ofFn, Function.comp_def]
  have e2 : (List.ofFn (fun j => x (c.succAbove j))).prod =
      ((List.ofFn (fun j => c.succAbove j)).map x).prod := by
    simp [List.map_ofFn, Function.comp_def]
  rw [e1, e2]
  have hmem : ∀ a, a ∈ (i :: List.ofFn (fun j => i.succAbove (c'.succAbove j))) ↔ a ≠ c := by
    intro a
    simp only [List.mem_cons, List.mem_ofFn]
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact hic
      · rw [← hc']
        intro h
        exact Fin.succAbove_ne c' j (Fin.succAbove_right_injective h)
    · intro ha
      by_cases hai : a = i
      · exact Or.inl hai
      · right
        obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hai
        have hz : z ≠ c' := by
          rintro rfl
          exact ha hc'
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hz
        exact ⟨j, rfl⟩
  have hperm : (i :: List.ofFn (fun j => i.succAbove (c'.succAbove j))).Perm
      (List.ofFn (fun j => c.succAbove j)) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro a
      rw [hmem a, List.mem_ofFn]
      constructor
      · intro ha
        exact Fin.exists_succAbove_eq ha
      · rintro ⟨j, rfl⟩
        exact Fin.succAbove_ne c j
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · rw [List.mem_ofFn]
        rintro ⟨j, hj⟩
        exact Fin.succAbove_ne i _ hj
      · exact List.nodup_ofFn.2 (fun a b h =>
          Fin.succAbove_right_injective (Fin.succAbove_right_injective h))
    · exact List.nodup_ofFn.2 (fun a b h => Fin.succAbove_right_injective h)
  apply List.Perm.prod_eq' (hperm.map x)
  apply List.pairwise_of_forall_mem_list
  intro u hu v hv
  rw [List.mem_map] at hu hv
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact hcomm a b ((hmem a).1 ha) ((hmem b).1 hb)
def StarStmt (k : ℕ) : Prop :=
  ∀ (x : Fin (k + 1) → R) (c : Fin (k + 1)) (anti : Fin (k + 1) → Bool),
    (∀ a b, a ≠ c → b ≠ c → Commute (x a) (x b)) →
    (∀ a, a ≠ c → x a * x c = if anti a then -(x c * x a) else x c * x a) →
    sig x = ((Nat.factorial (k + 1) : ℂ) *
        cst ((Finset.univ.filter (fun a => a ≠ c ∧ anti a = true)).card)) •
      (x c * (List.ofFn (fun j => x (c.succAbove j))).prod)
theorem card_split {k : ℕ} (c i : Fin (k + 2)) (hic : i ≠ c) (c' : Fin (k + 1))
    (hc' : i.succAbove c' = c) (anti : Fin (k + 2) → Bool) :
    (Finset.univ.filter (fun a => a ≠ c ∧ anti a = true)).card =
      (if anti i then 1 else 0) +
        (Finset.univ.filter (fun a => a ≠ c' ∧ anti (i.succAbove a) = true)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  congr 1
  · by_cases h : anti i <;> simp [h, hic]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have : (i.succAbove j = c) ↔ (j = c') := by
      rw [← hc']
      exact Fin.succAbove_right_injective.eq_iff
    simp only [ne_eq, this]
theorem star_term {k : ℕ} (IH : StarStmt (R := R) k) (x : Fin (k + 2) → R) (c i : Fin (k + 2))
    (hic : i ≠ c) (anti : Fin (k + 2) → Bool)
    (hcomm : ∀ a b, a ≠ c → b ≠ c → Commute (x a) (x b))
    (hc : ∀ a, a ≠ c → x a * x c = if anti a then -(x c * x a) else x c * x a)
    (ℓ : ℕ) (hℓ : (Finset.univ.filter (fun a => a ≠ c ∧ anti a = true)).card = ℓ) :
    x i * sig (fun j => x (i.succAbove j)) =
      ((Nat.factorial (k + 1) : ℂ) * (if anti i then -cst (ℓ - 1) else cst ℓ)) •
      (x c * (List.ofFn (fun j => x (c.succAbove j))).prod) := by
  obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq (Ne.symm hic)
  have hne : ∀ a, a ≠ c' → i.succAbove a ≠ c := by
    intro a ha h
    rw [← hc'] at h
    exact ha (Fin.succAbove_right_injective h)
  have hy := IH (fun j => x (i.succAbove j)) c' (fun j => anti (i.succAbove j))
    (fun a b ha hb => hcomm _ _ (hne a ha) (hne b hb))
    (fun a ha => by rw [hc']; exact hc _ (hne a ha))
  rw [card_split c i hic c' hc' anti] at hℓ
  rw [hy, hc']
  rw [mul_smul_comm, ← mul_assoc, hc i hic]
  by_cases ha : anti i
  · simp only [ha, if_true] at hℓ ⊢
    rw [neg_mul, mul_assoc, prod_cons_eq x c i hic c' hc' hcomm, smul_neg, ← neg_smul]
    have : ℓ - 1 = (Finset.univ.filter (fun a => a ≠ c' ∧ anti (i.succAbove a) = true)).card := by
      omega
    rw [this]
    congr 1
    ring
  · simp only [ha, Bool.false_eq_true, if_false, zero_add] at hℓ ⊢
    rw [mul_assoc, prod_cons_eq x c i hic c' hc' hcomm, hℓ]
theorem coef_id (k ℓ ν : ℕ) (h : ν + ℓ = k + 1) :
    (Nat.factorial (k + 1) : ℂ) + (Nat.factorial (k + 1) : ℂ) *
      ((ℓ : ℂ) * -cst (ℓ - 1) + (ν : ℂ) * cst ℓ) =
    (Nat.factorial (k + 1 + 1) : ℂ) * cst ℓ := by
  have hrec := cst_rec ℓ
  have hν : (ν : ℂ) = (k : ℂ) + 1 - ℓ := by
    have := congrArg (fun n : ℕ => (n : ℂ)) h
    push_cast at this
    linear_combination this
  rw [hν, Nat.factorial_succ (k + 1)]
  push_cast
  linear_combination (-(↑(Nat.factorial (k + 1)) : ℂ)) * hrec
theorem sig_star : ∀ k : ℕ, StarStmt (R := R) k := by
  intro k
  induction k with
  | zero =>
    intro x c anti _ _
    have hc : c = 0 := Fin.fin_one_eq_zero c
    subst hc
    have hE : (Finset.univ.filter (fun a : Fin (0 + 1) => a ≠ 0 ∧ anti a = true)) = ∅ := by
      ext a
      simp [Fin.fin_one_eq_zero a]
    rw [hE, sig_succ]
    simp [sig, cst]
  | succ k IH =>
    intro x c anti hcomm hc
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (Finset.univ.filter (fun a => a ≠ c ∧ anti a = true)).card = ℓ :=
      ⟨_, rfl⟩
    rw [hℓ]
    rw [sig_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have hterm_c : x c * sig (fun j => x (c.succAbove j)) =
        (Nat.factorial (k + 1) : ℂ) • (x c * (List.ofFn (fun j => x (c.succAbove j))).prod) := by
      rw [sig_of_commute _ (fun a b => hcomm _ _ (Fin.succAbove_ne c a) (Fin.succAbove_ne c b)),
        mul_smul_comm]
    rw [hterm_c]
    rw [Finset.sum_congr rfl (fun i hi => star_term IH x c i (Finset.ne_of_mem_erase hi) anti
      hcomm hc ℓ hℓ)]
    rw [← Finset.sum_smul, ← add_smul]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hA : ((Finset.univ.erase c).filter (fun i => anti i = true)).card = ℓ := by
      rw [← hℓ]
      congr 1
      ext a
      simp [and_comm]
    have hB : ((Finset.univ.erase c).filter (fun i => ¬ anti i = true)).card + ℓ = k + 1 := by
      rw [← hA, add_comm, Finset.card_filter_add_card_filter_not]
      simp
    rw [hA]
    exact coef_id k ℓ _ hB
section Pauli
variable {Q : Type} [Fintype Q]
theorem signedOp_ca (S T : SignedPauli Q) :
    Commute (signedOp S) (signedOp T) ∨
      signedOp S * signedOp T = -(signedOp T * signedOp S) := by
  rcases pauliOp_commute_or_anticommute S.word T.word with h | h
  · left
    unfold signedOp
    exact (h.smul_left _).smul_right _
  · right
    unfold signedOp
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h, smul_neg, mul_comm]
theorem signedOp_ne_zero (S : SignedPauli Q) : signedOp S ≠ 0 := by
  intro h
  have h1 := signedOp_mul_self S
  rw [h, zero_mul] at h1
  exact zero_ne_one h1
theorem not_comm_of_anti (S T : SignedPauli Q)
    (h : signedOp S * signedOp T = -(signedOp T * signedOp S)) :
    ¬ Commute (signedOp S) (signedOp T) := by
  intro hc
  have h2 : signedOp S * signedOp T = 0 := by
    have : (2 : ℂ) • (signedOp S * signedOp T) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      rw [hc.eq, add_neg_cancel]
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have : signedOp T = 0 := by
    calc signedOp T = signedOp S * (signedOp S * signedOp T) := by
          rw [← mul_assoc, signedOp_mul_self, one_mul]
      _ = 0 := by rw [h2, mul_zero]
  exact signedOp_ne_zero T this
theorem pauliNorm_prod_signed_le {k : ℕ} (S : Fin k → SignedPauli Q) :
    pauliNorm (List.ofFn (fun j => signedOp (S j))).prod ≤ 1 := by
  refine (pauliNorm_list_prod_le _).trans ?_
  simp [List.map_ofFn, Function.comp_def, pauliNorm_signedOp]
def HasAnti {k : ℕ} (S : Fin k → SignedPauli Q) : Prop :=
  ∃ i j, i ≠ j ∧ signedOp (S i) * signedOp (S j) = -(signedOp (S j) * signedOp (S i))
theorem sig_bound : ∀ (k : ℕ) (S : Fin (k + 1) → SignedPauli Q), HasAnti S →
    pauliNorm (sig (fun i => signedOp (S i))) ≤ (Nat.factorial (k + 1) : ℝ) / 3 := by
  intro k
  induction k with
  | zero =>
    rintro S ⟨i, j, hij, -⟩
    exact absurd ((Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm) hij
  | succ k IH =>
    intro S hS
    by_cases hall : ∀ c : Fin (k + 2), HasAnti (fun j => S (c.succAbove j))
    · rw [sig_succ]
      refine (pauliNorm_sum_le _ _).trans ?_
      have hb : ∀ i : Fin (k + 2), pauliNorm (signedOp (S i) *
          sig (fun j => signedOp (S (i.succAbove j)))) ≤ (Nat.factorial (k + 1) : ℝ) / 3 := by
        intro i
        refine (pauliNorm_mul_le _ _).trans ?_
        rw [pauliNorm_signedOp, one_mul]
        exact IH _ (hall i)
      refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.factorial_succ (k + 1)]
      push_cast
      ring_nf
      rfl
    · push Not at hall
      obtain ⟨c, hc⟩ := hall
      set x : Fin (k + 2) → Op Q := fun i => signedOp (S i) with hx
      have hnot : ∀ a b, a ≠ c → b ≠ c → a ≠ b → ¬ (x a * x b = -(x b * x a)) := by
        intro a b ha hb hab hanti
        obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
        exact hc ⟨a', b', fun h => hab (by rw [h]), hanti⟩
      have hcomm : ∀ a b, a ≠ c → b ≠ c → Commute (x a) (x b) := by
        intro a b ha hb
        by_cases hab : a = b
        · rw [hab]
        · rcases signedOp_ca (S a) (S b) with h | h
          · exact h
          · exact absurd h (hnot a b ha hb hab)
      let anti : Fin (k + 2) → Bool := fun a => decide (x a * x c = -(x c * x a))
      have hcc : ∀ a, a ≠ c → x a * x c = if anti a then -(x c * x a) else x c * x a := by
        intro a _
        by_cases h : x a * x c = -(x c * x a)
        · simp [anti, h]
        · have : anti a = false := by simp [anti, h]
          rw [this, if_neg (by simp)]
          rcases signedOp_ca (S a) (S c) with h' | h'
          · exact h'.eq
          · exact absurd h' h
      have hstar := sig_star (k + 1) x c anti hcomm hcc
      obtain ⟨i0, j0, hij, hanti⟩ := hS
      have hℓ : 1 ≤ (Finset.univ.filter (fun a => a ≠ c ∧ anti a = true)).card := by
        apply Finset.card_pos.2
        by_cases hi0 : i0 = c
        · subst hi0
          refine ⟨j0, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Ne.symm hij, ?_⟩
          simp only [anti, decide_eq_true_eq]
          change signedOp (S j0) * signedOp (S i0) = -(signedOp (S i0) * signedOp (S j0))
          rw [hanti, neg_neg]
        · by_cases hj0 : j0 = c
          · subst hj0
            refine ⟨i0, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hi0, by simpa [anti] using hanti⟩
          · exact absurd hanti (hnot i0 j0 hi0 hj0 hij)
      rw [hstar, pauliNorm_smul, norm_mul]
      have h1 : pauliNorm (x c * (List.ofFn (fun j => x (c.succAbove j))).prod) ≤ 1 := by
        refine (pauliNorm_mul_le _ _).trans ?_
        rw [show x c = signedOp (S c) from rfl, pauliNorm_signedOp, one_mul]
        exact pauliNorm_prod_signed_le (fun j => S (c.succAbove j))
      have h2 := cst_le_third _ hℓ
      have h3 : ‖((Nat.factorial (k + 1 + 1) : ℕ) : ℂ)‖ = (Nat.factorial (k + 2) : ℝ) := by
        rw [Complex.norm_natCast]
      rw [h3]
      have hf : (0 : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by positivity
      calc (Nat.factorial (k + 2) : ℝ) * ‖cst _‖ *
            pauliNorm (x c * (List.ofFn (fun j => x (c.succAbove j))).prod)
          ≤ (Nat.factorial (k + 2) : ℝ) * (1 / 3) * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hf) h1 (pauliNorm_nonneg _)
            positivity
        _ = (Nat.factorial (k + 1 + 1) : ℝ) / 3 := by ring
end Pauli
end SPE_SY
open SharpPauliEntanglement.Exact in
theorem SPE_SY.solution_aux {Q : Type} [Fintype Q] {M : ℕ} [inst : DecidableEq Q]
    (S : Fin M → SignedPauli Q)
    (hanti : ∃ i j, i ≠ j ∧ signedOp (S i) * signedOp (S j) =
      -(signedOp (S j) * signedOp (S i))) :
    pauliNorm (symmetrizedProduct S) ≤ (1 / 3 : ℝ) := by
  obtain rfl : inst = Classical.decEq _ := Subsingleton.elim _ _
  obtain ⟨i, -⟩ := id hanti
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by have := i.isLt; omega⟩
  have hb := SPE_SY.sig_bound k S hanti
  change pauliNorm (((Nat.factorial (k + 1) : ℂ)⁻¹) • SPE_SY.sig (fun i => signedOp (S i))) ≤ _
  rw [pauliNorm_smul, norm_inv, Complex.norm_natCast]
  have hf : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [inv_mul_le_iff₀ hf]
  calc pauliNorm (SPE_SY.sig fun i => signedOp (S i)) ≤ (Nat.factorial (k + 1) : ℝ) / 3 := hb
    _ = (Nat.factorial (k + 1) : ℝ) * (1 / 3) := by ring
open SharpPauliEntanglement.Exact in
theorem solution {n M : ℕ} (S : Fin M → SignedPauli (Fin n))
    (hanti : ∃ i j, i ≠ j ∧ signedOp (S i) * signedOp (S j) =
      -(signedOp (S j) * signedOp (S i))) :
    pauliNorm (symmetrizedProduct S) ≤ (1 / 3 : ℝ) :=
  SPE_SY.solution_aux S hanti
