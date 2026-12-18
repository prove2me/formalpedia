-- Prove2me | solution 1 for OracleDistill.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:50:34.692488+00:00
-- url     : https://prove2.me/submissions/8951ce3e-5b6f-442a-9dbc-c01b8c2dd4a2

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L25

/-- The support of a bit string. -/
def supp {n : ℕ} (c : Bits n) : Finset (Fin n) := Finset.univ.filter fun i => c i = true

lemma weight_eq {n : ℕ} (c : Bits n) : weight c = (supp c).card := rfl

lemma dotB_eq {n : ℕ} (a z : Bits n) : dotB a z = (supp a ∩ supp z).card := by
  unfold dotB supp
  congr 1
  ext i
  simp

lemma supp_bij {n : ℕ} (k : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), f (supp c) =
      ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f T := by
  apply Finset.sum_nbij' (fun c => supp c) (fun T i => decide (i ∈ T))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [Finset.mem_powersetCard, ← weight_eq, hc]
  · intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    have hf : supp (fun i => decide (i ∈ T)) = T := by ext i; simp [supp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [weight_eq, hf]; exact hT'.2
  · intro c _; funext i; simp [supp]
  · intro T _; ext i; simp [supp]
  · intro c _; rfl

/-- `#{T : |T| = k, |T ∩ S| = j} = C(|S|, j) C(n − |S|, k − j)`. -/
lemma count_inter {n : ℕ} (S : Finset (Fin n)) (k j : ℕ) (hj : j ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      fun T => (T ∩ S).card = j).card = S.card.choose j * (n - S.card).choose (k - j) := by
  have hSc : (Sᶜ).card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← hSc, ← Finset.card_powersetCard j S, ← Finset.card_powersetCard (k - j) Sᶜ,
    ← Finset.card_product]
  symm
  apply Finset.card_nbij' (fun AB => AB.1 ∪ AB.2) (fun T => (T ∩ S, T \ S))
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := hAB
    have hdisj : Disjoint AB.1 AB.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := hB1 hx2
      rw [Finset.mem_compl] at this
      exact this (hA1 hx1)
    have hBS : AB.2 ∩ S = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hx hxS; have := hB1 hx; rw [Finset.mem_compl] at this; exact this hxS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hA2, hB2]; omega
    · rw [Finset.union_inter_distrib_right, hBS, Finset.union_empty,
        Finset.inter_eq_left.mpr hA1, hA2]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨-, hTk⟩, hTj⟩ := hT
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hTj⟩, ⟨?_, ?_⟩⟩
    · intro x hx; rw [Finset.mem_sdiff] at hx; exact Finset.mem_compl.mpr hx.2
    · have := Finset.card_sdiff_add_card_inter T S
      omega
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, -⟩, ⟨hB1, -⟩⟩ := hAB
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact hx
        · have := hB1 hx; rw [Finset.mem_compl] at this; exact absurd hxS this
      · intro hx; exact ⟨Or.inl hx, hA1 hx⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd (hA1 hx) hxS
        · exact hx
      · intro hx
        have := hB1 hx; rw [Finset.mem_compl] at this
        exact ⟨Or.inr hx, this⟩
  · intro T _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

/-- The Krawtchouk polynomial as a character sum. -/
lemma kraw_eq {n : ℕ} (k : ℕ) (z : Bits n) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), (-1 : ℝ) ^ dotB c z =
      kraw n k (weight z) := by
  simp_rw [dotB_eq]
  rw [supp_bij k (fun T => (-1 : ℝ) ^ (T ∩ supp z).card)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (T ∩ supp z).card) (t := Finset.range (k + 1))]
  · unfold kraw
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by simp at hj; omega
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, nsmul_eq_mul, count_inter (supp z) k j hjk, ← weight_eq]
    push_cast
    ring
  · intro T hT
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := supp z))
    rw [(Finset.mem_powersetCard.mp hT).2] at this
    simp only [Finset.mem_range]; omega

/-- `(-1)^{c·z}` as a product over the qubits. -/
lemma chi_prod {n : ℕ} (a z : Bits n) :
    (-1 : ℝ) ^ dotB a z = ∏ i, (if (a i && z i) = true then (-1 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma chi_xor {n : ℕ} (a b z : Bits n) :
    (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z = (-1 : ℝ) ^ dotB (xorB a b) z := by
  rw [chi_prod, chi_prod, chi_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

/-- The marginal of `ψ` on the `n` qubits. -/
noncomputable def q {n : ℕ} {E : Type} [Fintype E] (ψ : Bits n × E → ℂ) (z : Bits n) : ℝ :=
  ∑ e, ‖ψ (z, e)‖ ^ 2

/-- The Fourier coefficients of the marginal. -/
noncomputable def F {n : ℕ} {E : Type} [Fintype E] (ψ : Bits n × E → ℂ) (c : Bits n) : ℝ :=
  ∑ z, (-1 : ℝ) ^ dotB c z * q ψ z

lemma F_eq {n : ℕ} {E : Type} [Fintype E] (ψ : Bits n × E → ℂ) (c : Bits n) :
    F ψ c = ∑ ze : Bits n × E, (-1 : ℝ) ^ dotB c ze.1 * ‖ψ ze‖ ^ 2 := by
  unfold F q
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]

lemma ip_eq {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (ψ : Bits n × E → ℂ) (a b : Bits n) :
    ip ψ ((zOn (E := E) a * zOn b) *ᵥ ψ) = ((F ψ (xorB a b) : ℝ) : ℂ) := by
  have hz : ∀ c : Bits n, zOn (E := E) c = diagonal fun ze : Bits n × E => sgn c ze.1 * 1 := by
    intro c
    unfold zOn zStr
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  rw [hz, hz, Matrix.diagonal_mul_diagonal, F_eq]
  unfold ip
  push_cast
  apply Finset.sum_congr rfl
  intro ze _
  rw [Matrix.mulVec_diagonal]
  have h1 : sgn a ze.1 * 1 * (sgn b ze.1 * 1) = (((-1 : ℝ) ^ dotB (xorB a b) ze.1 : ℝ) : ℂ) := by
    rw [← chi_xor]; unfold sgn; push_cast; ring
  rw [h1]
  have h2 : star (ψ ze) * ψ ze = ((‖ψ ze‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [show star (ψ ze) * ((((-1 : ℝ) ^ dotB (xorB a b) ze.1 : ℝ) : ℂ) * ψ ze) =
    (((-1 : ℝ) ^ dotB (xorB a b) ze.1 : ℝ) : ℂ) * (star (ψ ze) * ψ ze) by ring, h2]
  push_cast; ring

lemma F_zero {n : ℕ} {E : Type} [Fintype E] (ψ : Bits n × E → ℂ) (hψ : IsUnitVec ψ) :
    F ψ (fun _ => false) = 1 := by
  rw [F_eq]
  have : ∀ ze : Bits n × E, (-1 : ℝ) ^ dotB (fun _ => false) ze.1 = 1 := by
    intro ze; unfold dotB; simp
  simp_rw [this, one_mul]
  exact hψ

lemma xor_self_eq {n : ℕ} (a b : Bits n) : xorB a b = (fun _ => false) ↔ a = b := by
  constructor
  · intro h; funext i; have := congrFun h i; unfold xorB at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h; subst h; funext i; unfold xorB; simp

lemma weight_zero_iff {n : ℕ} (c : Bits n) : weight c = 0 ↔ c = fun _ => false := by
  unfold weight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; have := h (Finset.mem_univ i); simpa using this
  · intro h i _; rw [h]; simp

lemma weight_xor_le {n : ℕ} (a b : Bits n) : weight (xorB a b) ≤ weight a + weight b := by
  unfold weight
  calc (Finset.univ.filter fun i => xorB a b i = true).card
      ≤ ((Finset.univ.filter fun i => a i = true) ∪ (Finset.univ.filter fun i => b i = true)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        unfold xorB at hi
        cases ha : a i <;> cases hb : b i <;> simp_all
    _ ≤ _ := Finset.card_union_le _ _

lemma weight_le {n : ℕ} (c : Bits n) : weight c ≤ n := by
  unfold weight
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => c i = true)
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- The EOC as vanishing of the low-weight Fourier coefficients of the marginal. -/
lemma eoc_iff {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (ψ : Bits n × E → ℂ)
    (hψ : IsUnitVec ψ) (r : ℕ) :
    EOCext ψ r ↔ ∀ c : Bits n, 1 ≤ weight c → weight c ≤ 2 * r → F ψ c = 0 := by
  constructor
  · intro h c hc1 hc2
    -- split `c = a ⊕ b` with `|a|, |b| ≤ r`, `a ≠ b`
    obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq (s := supp c) (n := min (weight c) r)
      (by rw [← weight_eq]; exact min_le_left _ _)
    set a : Bits n := fun i => decide (i ∈ A) with ha
    set b : Bits n := xorB c a with hb
    have hsuppa : supp a = A := by ext i; simp [supp, ha]
    have hwa : weight a = min (weight c) r := by rw [weight_eq, hsuppa, hAcard]
    have hab : xorB a b = c := by
      funext i; rw [hb]; unfold xorB; cases a i <;> cases c i <;> simp
    have hwb : weight b ≤ r := by
      -- `b = c \ A`
      have hsuppb : supp b = supp c \ A := by
        ext i
        simp only [supp, hb, ha, xorB, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff]
        by_cases hi : i ∈ A
        · have := hA hi
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
          simp [hi, this]
        · simp [hi]
      rw [weight_eq, hsuppb, Finset.card_sdiff_of_subset hA, hAcard, ← weight_eq]
      omega
    have hne : a ≠ b := by
      intro hab'
      rw [← xor_self_eq] at hab'
      rw [hab'] at hab
      rw [← hab, (weight_zero_iff _).mpr rfl] at hc1
      omega
    have := h a b (by rw [hwa]; exact min_le_right _ _) hwb
    rw [if_neg hne, ip_eq, hab] at this
    exact_mod_cast this
  · intro h a b ha hb
    rw [ip_eq]
    split_ifs with hab
    · subst hab
      rw [(xor_self_eq a a).mpr rfl, F_zero ψ hψ]; simp
    · have h1 : 1 ≤ weight (xorB a b) := by
        by_contra hc
        push_neg at hc
        have := (weight_zero_iff (xorB a b)).mp (by omega)
        exact hab ((xor_self_eq a b).mp this)
      have h2 : weight (xorB a b) ≤ 2 * r := by
        have := weight_xor_le a b; omega
      rw [h (xorB a b) h1 h2]; simp

/-- `F` is invariant under qubit permutations. -/
lemma F_perm {n : ℕ} {E : Type} [Fintype E] (ψ : Bits n × E → ℂ) (hsym : PermSymmetric ψ)
    (c : Bits n) (σ : Equiv.Perm (Fin n)) : F ψ (c ∘ σ) = F ψ c := by
  unfold F
  let e : Bits n ≃ Bits n :=
    { toFun := fun z => z ∘ σ.symm, invFun := fun z => z ∘ σ,
      left_inv := fun z => by funext i; simp, right_inv := fun z => by funext i; simp }
  apply Fintype.sum_equiv e
  intro z
  have h1 : dotB (c ∘ σ) z = dotB c (e z) := by
    unfold dotB
    apply Finset.card_nbij' (fun i => σ i) (fun j => σ.symm j)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Function.comp,
        Bool.and_eq_true] at hi ⊢
      simpa [e] using hi
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Function.comp,
        Bool.and_eq_true] at hj ⊢
      simpa [e] using hj
    · intro i _; simp
    · intro j _; simp
  have h2 : q ψ z = q ψ (e z) := by
    unfold q
    apply Finset.sum_congr rfl
    intro x _
    show ‖ψ (z, x)‖ ^ 2 = ‖ψ (z ∘ σ.symm, x)‖ ^ 2
    rw [hsym]
  rw [h1, h2]

/-- Bit strings of equal weight are related by a qubit permutation. -/
lemma exists_perm {n : ℕ} (c c' : Bits n) (h : weight c = weight c') :
    ∃ σ : Equiv.Perm (Fin n), c' = c ∘ σ := by
  have h1 : Fintype.card {i // c' i = true} = Fintype.card {i // c i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h.symm
  have h2 : Fintype.card {i // ¬ c' i = true} = Fintype.card {i // ¬ c i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun i => c' i = true)).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun i => c i = true)))
  refine ⟨σ, ?_⟩
  funext i
  by_cases hi : c' i = true
  · have : σ i = (e1 ⟨i, hi⟩ : Fin n) := by
      simp only [σ, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i => c' i = true) hi]
      rfl
    show c' i = c (σ i)
    rw [this, hi]
    exact ((e1 ⟨i, hi⟩).2).symm
  · have : σ i = (e2 ⟨i, hi⟩ : Fin n) := by
      simp only [σ, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i => c' i = true) hi]
      rfl
    show c' i = c (σ i)
    rw [this]
    have h3 := (e2 ⟨i, hi⟩).2
    simp only [Bool.not_eq_true] at hi h3
    rw [hi, h3]

lemma card_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have := supp_bij (n := n) j (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- The Krawtchouk moments of the weight distribution as sums of Fourier coefficients. -/
lemma moment_eq {n : ℕ} {E : Type} [Fintype E] (ψ : Bits n × E → ℂ) (k : ℕ) :
    ∑ w ∈ Finset.range (n + 1), weightDist ψ w * kraw n k w =
      ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), F ψ c := by
  unfold weightDist
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e1 : ∀ ze : Bits n × E, ∑ w ∈ Finset.range (n + 1),
      (if weight ze.1 = w then ‖ψ ze‖ ^ 2 else 0) * kraw n k w = ‖ψ ze‖ ^ 2 * kraw n k (weight ze.1) := by
    intro ze
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le _)))]
  simp_rw [e1, ← kraw_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [F_eq]
  apply Finset.sum_congr rfl
  intro ze _
  ring

end L25

/-- **Lemma 25** (Error orthogonality as Krawtchouk moments; arXiv:2609.31596v1, Lemma 25, p. 64). A
permutation-symmetric state `|ψ⟩` on `n` qubits (possibly entangled with additional registers)
satisfies the EOC (A2) if and only if `∑_{w=0}^n p_w K_k(w) = δ_{k,0}`, `k = 0, 1, …, 2r` (D3), where
`p_w = ⟨ψ|Π_w|ψ⟩` is the weight distribution. (`ψ` is a unit vector on `Bits n × E`.) -/
theorem solution {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (ψ : Bits n × E → ℂ)
    (hψ : IsUnitVec ψ) (hsym : PermSymmetric ψ) (r : ℕ) :
    EOCext ψ r ↔ ∀ k ≤ 2 * r,
      ∑ w ∈ Finset.range (n + 1), weightDist ψ w * kraw n k w = if k = 0 then 1 else 0 := by
  rw [L25.eoc_iff ψ hψ r]
  simp_rw [L25.moment_eq]
  constructor
  · intro hF k hk
    split_ifs with hk0
    · subst hk0
      have : (Finset.univ.filter fun c : Bits n => weight c = 0) = {fun _ => false} := by
        ext c; simp [L25.weight_zero_iff]
      rw [this, Finset.sum_singleton, L25.F_zero ψ hψ]
    · apply Finset.sum_eq_zero
      intro c hc
      have hw := (Finset.mem_filter.mp hc).2
      exact hF c (by omega) (by omega)
  · intro hM c hc1 hc2
    have h := hM (weight c) hc2
    rw [if_neg (by omega)] at h
    have hall : ∀ c' ∈ (Finset.univ.filter fun c' : Bits n => weight c' = weight c),
        L25.F ψ c' = L25.F ψ c := by
      intro c' hc'
      obtain ⟨σ, hσ⟩ := L25.exists_perm c c' (Finset.mem_filter.mp hc').2.symm
      rw [hσ, L25.F_perm ψ hsym]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, L25.card_weight, nsmul_eq_mul] at h
    have hne : (n.choose (weight c) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (L25.weight_le c)).ne'
    exact (mul_eq_zero.mp h).resolve_left hne
