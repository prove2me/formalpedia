-- Prove2me | solution 1 for DecCosetMoE.claim_1_thm20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:52:39.419484+00:00
-- url     : https://prove2.me/submissions/b4d5d01a-7d8d-47d1-a9b7-3083e9f68738

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open DecCosetMoE

lemma c1_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a

lemma c1_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases c1_zmod2_cases a with rfl | rfl <;> rcases c1_zmod2_cases b with rfl | rfl <;>
    simp [sgn, h11]

lemma c1_sgn_zero : sgn 0 = 1 := by
  simp [sgn]

lemma c1_sgn_one : sgn 1 = -1 := by
  simp [sgn]

lemma c1_ite_eq (a m : ZMod 2) (f : ℂ) :
    (if a = m then f else 0) = (1 + sgn a * sgn m) / 2 * f := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases c1_zmod2_cases a with rfl | rfl <;> rcases c1_zmod2_cases m with rfl | rfl <;>
    simp [sgn]

lemma c1_ip_add_left {M : ℕ} (x y t : F2V M) : ip (x + y) t = ip x t + ip y t := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma c1_ip_add_right {M : ℕ} (t x y : F2V M) : ip t (x + y) = ip t x + ip t y := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma c1_ip_comm {M : ℕ} (x y : F2V M) : ip x y = ip y x := by
  simp [ip, mul_comm]

lemma c1_add_self {M : ℕ} (x : F2V M) : x + x = 0 := by
  funext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (x i)

lemma c1_sub_eq_add {M : ℕ} (x y : F2V M) : x - y = x + y := by
  funext i
  simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

lemma c1_add_eq_zero_iff {M : ℕ} (x y : F2V M) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have : x + y + y = y := by rw [h, zero_add]
    rwa [add_assoc, c1_add_self, add_zero] at this
  · rintro rfl
    exact c1_add_self x

lemma c1_card_F2V (M : ℕ) : Fintype.card (F2V M) = 2 ^ M := by
  simp [F2V, ZMod.card]

lemma c1_sum_sgn {M : ℕ} (w : F2V M) :
    ∑ t : F2V M, sgn (ip w t) = if w = 0 then (2 : ℂ) ^ M else 0 := by
  classical
  split_ifs with hw
  · subst hw
    have h0 : ∀ t : F2V M, ip (0 : F2V M) t = 0 := fun t => by simp [ip]
    simp only [h0, sgn, if_true]
    simp [Finset.card_univ]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have hwi : w i = 1 := by
      rcases c1_zmod2_cases (w i) with h | h
      · exact absurd h hi
      · exact h
    have hwe : ip w (Pi.single i 1) = 1 := by
      simp [ip, Pi.single_apply, hwi]
    have hshift : ∀ t : F2V M, sgn (ip w (t + Pi.single i 1)) = - sgn (ip w t) := by
      intro t
      rw [c1_ip_add_right, c1_sgn_add, hwe, c1_sgn_one]
      ring
    have hS : ∑ t : F2V M, sgn (ip w t) = ∑ t : F2V M, sgn (ip w (t + Pi.single i 1)) :=
      (Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : F2V M)) (fun t => sgn (ip w t))).symm
    rw [Finset.sum_congr rfl (fun t _ => hshift t), Finset.sum_neg_distrib] at hS
    linear_combination (1 / 2 : ℂ) * hS

lemma c1_cosetState_apply {M : ℕ} (A : Finset (F2V M)) (s t x y : F2V M) :
    cosetState A s t x y =
      (if x + s ∈ A then (1 : ℂ) else 0) * (if y + s ∈ A then (1 : ℂ) else 0) *
        sgn (ip (x + y) t) / (A.card : ℂ) := by
  classical
  have hsgn_star : ∀ b : ZMod 2, star (sgn b) = sgn b := by
    intro b; unfold sgn; split_ifs <;> simp
  have hsq : ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) * ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) =
      (A.card : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hxy : ip (x + s) t + ip (y + s) t = ip (x + y) t := by
    rw [← c1_ip_add_left]
    congr 1
    calc x + s + (y + s) = x + y + (s + s) := by abel
      _ = x + y := by rw [c1_add_self, add_zero]
  have hstar : star ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) = ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) := by
    simp
  simp only [cosetState, ketbra, cosetVec, Matrix.of_apply, c1_sub_eq_add]
  split_ifs with h1 h2 h2
  · rw [star_div₀, hsgn_star, hstar, ← hxy, c1_sgn_add]
    rw [div_mul_div_comm, hsq]
    ring
  · simp
  · simp
  · simp

lemma c1_prod_sum {M : ℕ} (a b : ℂ) (g1 g2 h1 h2 : F2V M → ℂ) :
    ∑ st : F2V M × F2V M, (a * (g1 st.1 * h1 st.2) + b * (g2 st.1 * h2 st.2)) =
      a * ((∑ s, g1 s) * (∑ t, h1 t)) + b * ((∑ s, g2 s) * (∑ t, h2 t)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma c1_sum_ind {M : ℕ} (A : Finset (F2V M)) (x : F2V M) :
    ∑ s : F2V M, (if x + s ∈ A then (1 : ℂ) else 0) = (A.card : ℂ) := by
  have h := Equiv.sum_comp (Equiv.addLeft x) (fun s' => if s' ∈ A then (1 : ℂ) else 0)
  calc _ = ∑ i : F2V M, (if i ∈ A then (1 : ℂ) else 0) := h
    _ = (A.card : ℂ) := by simp

lemma c1_sum_sgn_ind {M : ℕ} (A : Finset (F2V M)) (v x : F2V M) (hvA : ∀ a ∈ A, ip a v = 0) :
    ∑ s : F2V M, sgn (ip v s) * (if x + s ∈ A then (1 : ℂ) else 0) =
      sgn (ip v x) * (A.card : ℂ) := by
  classical
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  have hpt : ∀ s' : F2V M, sgn (ip v (Equiv.addLeft x s')) *
      (if x + Equiv.addLeft x s' ∈ A then (1 : ℂ) else 0) =
        sgn (ip v x) * (if s' ∈ A then (1 : ℂ) else 0) := by
    intro s'
    have hxx : x + (x + s') = s' := by rw [← add_assoc, c1_add_self, zero_add]
    simp only [Equiv.coe_addLeft, hxx]
    split_ifs with h
    · rw [c1_ip_add_right, c1_sgn_add, c1_ip_comm v s', hvA s' h, c1_sgn_zero]
      ring
    · simp
  rw [Finset.sum_congr rfl (fun s' _ => hpt s'), ← Finset.mul_sum]
  congr 1
  simp

/-- Entry formula for the conditioned ciphertext. -/
lemma c1_cipherGiven_apply (n : ℕ) (u v : F2V (2 * n)) (hu : u ≠ 0)
    (m : ZMod 2) (A : Finset (F2V (2 * n))) (hA0 : (0 : F2V (2 * n)) ∈ A)
    (hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) (huA : u ∈ A) (hvA : ∀ a ∈ A, ip a v = 0)
    (x y : F2V (2 * n)) :
    cosetCipherGiven n u v m A x y =
      ((2 : ℂ) ^ (2 * n))⁻¹ * ((if x = y then 1 else 0) +
        sgn m * ((if y = x + u then 1 else 0) * sgn (ip v x))) := by
  classical
  have hcardA : (A.card : ℂ) ≠ 0 := by
    have : 0 < A.card := Finset.card_pos.mpr ⟨0, hA0⟩
    exact_mod_cast this.ne'
  -- the sum over the filtered set
  have hsum : ∑ st ∈ Finset.univ.filter
        (fun st : F2V (2 * n) × F2V (2 * n) => ip u st.2 + ip v st.1 = m),
          cosetState A st.1 st.2 x y =
      (1 / 2) * ((∑ s : F2V (2 * n), (if x + s ∈ A then (1 : ℂ) else 0) *
            (if y + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ)) *
          (∑ t : F2V (2 * n), sgn (ip (x + y) t))) +
        (sgn m / 2) * ((∑ s : F2V (2 * n), sgn (ip v s) * ((if x + s ∈ A then (1 : ℂ) else 0) *
            (if y + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ))) *
          (∑ t : F2V (2 * n), sgn (ip (u + (x + y)) t))) := by
    rw [Finset.sum_filter, ← c1_prod_sum]
    refine Finset.sum_congr rfl (fun st _ => ?_)
    rw [c1_ite_eq, c1_cosetState_apply]
    simp only [c1_ip_add_left, c1_sgn_add]
    ring
  have hcount : ((Finset.univ.filter
        (fun st : F2V (2 * n) × F2V (2 * n) => ip u st.2 + ip v st.1 = m)).card : ℂ) =
      (2 : ℂ) ^ (2 * n) * (2 : ℂ) ^ (2 * n) / 2 := by
    rw [Finset.natCast_card_filter]
    have h1 : ∑ st : F2V (2 * n) × F2V (2 * n),
        (if ip u st.2 + ip v st.1 = m then (1 : ℂ) else 0) =
          (1 / 2) * ((∑ s : F2V (2 * n), (1 : ℂ)) * (∑ t : F2V (2 * n), (1 : ℂ))) +
            (sgn m / 2) * ((∑ s : F2V (2 * n), sgn (ip v s)) *
              (∑ t : F2V (2 * n), sgn (ip u t))) := by
      rw [← c1_prod_sum]
      refine Finset.sum_congr rfl (fun st _ => ?_)
      rw [c1_ite_eq, c1_sgn_add]
      beta_reduce
      ring
    rw [h1, c1_sum_sgn u, if_neg hu]
    simp [Finset.card_univ]
    ring
  simp only [cosetCipherGiven, mavg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hsum, hcount, c1_sum_sgn, c1_sum_sgn]
  by_cases hxy : x = y
  · subst hxy
    have hu' : ¬ (u + (x + x) = 0) := by rw [c1_add_self, add_zero]; exact hu
    have hxu : ¬ (x = x + u) := by
      intro h
      apply hu
      have : x + x = x + (x + u) := by rw [← h]
      rw [c1_add_self, ← add_assoc, c1_add_self, zero_add] at this
      exact this.symm
    rw [if_pos (c1_add_self x), if_neg hu', if_pos rfl, if_neg hxu]
    have hg1 : ∑ s : F2V (2 * n), (if x + s ∈ A then (1 : ℂ) else 0) *
        (if x + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ) = 1 := by
      have : ∀ s : F2V (2 * n), (if x + s ∈ A then (1 : ℂ) else 0) *
          (if x + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ) =
            (if x + s ∈ A then (1 : ℂ) else 0) * (A.card : ℂ)⁻¹ := by
        intro s; split_ifs <;> simp [div_eq_mul_inv]
      rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.sum_mul, c1_sum_ind,
        mul_inv_cancel₀ hcardA]
    rw [hg1]
    field_simp
    ring
  · by_cases hyu : y = x + u
    · subst hyu
      have h1 : ¬ (x + (x + u) = 0) := by
        have e : x + (x + u) = (x + x) + u := by abel
        rw [e, c1_add_self, zero_add]; exact hu
      have h2 : u + (x + (x + u)) = 0 := by
        have e : u + (x + (x + u)) = (x + x) + (u + u) := by abel
        rw [e, c1_add_self, c1_add_self, add_zero]
      rw [if_neg h1, if_pos h2, if_neg hxy, if_pos rfl]
      have hind : ∀ s : F2V (2 * n), (x + u + s ∈ A) ↔ (x + s ∈ A) := by
        intro s
        constructor
        · intro h
          have := hAadd _ h _ huA
          have e : x + u + s + u = x + s := by
            calc x + u + s + u = x + s + (u + u) := by abel
              _ = x + s := by rw [c1_add_self, add_zero]
          rwa [e] at this
        · intro h
          have := hAadd _ h _ huA
          have e : x + s + u = x + u + s := by abel
          rwa [e] at this
      have hg2 : ∑ s : F2V (2 * n), sgn (ip v s) * ((if x + s ∈ A then (1 : ℂ) else 0) *
          (if x + u + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ)) = sgn (ip v x) := by
        have : ∀ s : F2V (2 * n), sgn (ip v s) * ((if x + s ∈ A then (1 : ℂ) else 0) *
            (if x + u + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ)) =
              sgn (ip v s) * (if x + s ∈ A then (1 : ℂ) else 0) * (A.card : ℂ)⁻¹ := by
          intro s
          rw [if_congr (hind s) rfl rfl]
          split_ifs <;> simp [div_eq_mul_inv]
        rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.sum_mul, c1_sum_sgn_ind A v x hvA,
          mul_assoc, mul_inv_cancel₀ hcardA, mul_one]
      rw [hg2]
      field_simp
      ring
    · have h1 : ¬ (x + y = 0) := by rw [c1_add_eq_zero_iff]; exact hxy
      have h2 : ¬ (u + (x + y) = 0) := by
        intro h
        apply hyu
        have e : u + (x + y) = (x + u) + y := by abel
        rw [e, c1_add_eq_zero_iff] at h
        exact h.symm
      rw [if_neg h1, if_neg h2, if_neg hxy, if_neg hyu]
      simp

lemma c1_compatible_nonempty (n : ℕ) (u v : F2V (2 * n)) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ip u v = 0) : (compatible n u v).Nonempty := by
  classical
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (funext (fun i => Fin.elim0 i)) hu
    · exact h
  let f : F2V (2 * n) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ip x v
      map_add' := fun x y => c1_ip_add_left x y v
      map_smul' := fun c x => by simp [ip, Finset.mul_sum, mul_assoc] }
  have hf : ∀ x, f x = ip x v := fun x => rfl
  have huH : u ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf]; exact huv
  have hrange : LinearMap.range f = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have hvi : v i = 1 := by
      rcases c1_zmod2_cases (v i) with h | h
      · exact absurd h hi
      · exact h
    rw [eq_top_iff]
    intro c _
    refine ⟨c • Pi.single i 1, ?_⟩
    rw [map_smul, hf]
    simp [ip, Pi.single_apply, hvi]
  have hfrankH : Module.finrank (ZMod 2) (LinearMap.ker f) = 2 * n - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self] at h1
    have h2 : Module.finrank (ZMod 2) (F2V (2 * n)) = 2 * n := by simp [F2V]
    omega
  have hchain : ∀ k, 1 ≤ k → k ≤ 2 * n - 1 → ∃ W : Submodule (ZMod 2) (F2V (2 * n)),
      W ≤ LinearMap.ker f ∧ u ∈ W ∧ Module.finrank (ZMod 2) W = k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hk2
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · refine ⟨Submodule.span (ZMod 2) {u}, ?_, Submodule.mem_span_singleton_self u,
          finrank_span_singleton hu⟩
        rw [Submodule.span_le]
        simpa using huH
      · obtain ⟨W, hWH, huW, hWk⟩ := ih hkpos (by omega)
        have hlt : W < LinearMap.ker f := by
          refine lt_of_le_of_ne hWH ?_
          intro hEq
          rw [hEq, hfrankH] at hWk
          omega
        obtain ⟨x, hxH, hxW⟩ := SetLike.exists_of_lt hlt
        refine ⟨W ⊔ Submodule.span (ZMod 2) {x}, sup_le hWH ?_, Submodule.mem_sup_left huW, ?_⟩
        · rw [Submodule.span_le]
          simpa using hxH
        · rw [Submodule.finrank_sup_span_singleton hxW, hWk]
  obtain ⟨W, hWH, huW, hWn⟩ := hchain n hn (by omega)
  refine ⟨Finset.univ.filter (· ∈ W), ?_⟩
  rw [compatible, Finset.mem_filter, subspacesDim, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [W.zero_mem]
  · intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    exact W.add_mem hx hy
  · rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hWn]
  · simpa using huW
  · simp only [perpF, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    have ha' : a ∈ W := by simpa using ha
    have := hWH ha'
    rwa [LinearMap.mem_ker, hf] at this

theorem solution (n : ℕ) (k : CosetKey n) (m : ZMod 2) :
    (cosetUE n).enc k m =
        ((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)) ∧
      ∀ A ∈ compatible n k.1.1 k.1.2, cosetCipherGiven n k.1.1 k.1.2 m A =
        ((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)) := by
  classical
  have hu : k.1.1 ≠ 0 := k.2.1
  have hv : k.1.2 ≠ 0 := k.2.2.1
  have huv : ip k.1.1 k.1.2 = 0 := k.2.2.2
  have hgiven : ∀ A ∈ compatible n k.1.1 k.1.2, cosetCipherGiven n k.1.1 k.1.2 m A =
      ((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)) := by
    intro A hA
    rw [compatible, Finset.mem_filter, subspacesDim, Finset.mem_filter] at hA
    obtain ⟨⟨_, ⟨h0, hadd⟩, _⟩, huA, hvA⟩ := hA
    have hvA' : ∀ a ∈ A, ip a k.1.2 = 0 := by
      simp only [perpF, Finset.mem_filter] at hvA
      exact hvA.2
    ext x y
    rw [c1_cipherGiven_apply n _ _ hu m A h0 hadd huA hvA' x y]
    have key : (if y = x + k.1.1 then (1 : ℂ) else 0) * sgn (ip k.1.2 x) =
        (if x = y + k.1.1 then (1 : ℂ) else 0) * sgn (ip k.1.2 y) := by
      by_cases h : y = x + k.1.1
      · have h' : x = y + k.1.1 := by rw [h, add_assoc, c1_add_self, add_zero]
        rw [if_pos h, if_pos h', h, c1_ip_add_right, c1_sgn_add, c1_ip_comm k.1.2 k.1.1, huv,
          c1_sgn_zero, mul_one]
      · have h' : ¬ x = y + k.1.1 := by
          intro h'
          apply h
          rw [h', add_assoc, c1_add_self, add_zero]
        rw [if_neg h, if_neg h']
        simp
    rw [key]
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliX, pauliZ,
      Matrix.mul_diagonal]
  refine ⟨?_, hgiven⟩
  show mavg (compatible n k.1.1 k.1.2) (cosetCipherGiven n k.1.1 k.1.2 m) = _
  rw [mavg, Finset.sum_congr rfl hgiven, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (c1_compatible_nonempty n _ _ hu hv huv))
