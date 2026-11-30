-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:29.655908+00:00
-- url     : https://prove2.me/submissions/7be90c2c-ca45-45e6-adb0-caa99f47bd9f

import Mathlib
import Definitions.hex_74.hex_12.Def_ParityBarrier563_Trilinear_TrilinearFunction

set_option autoImplicit false


namespace ParityBarrier563.Trilinear.L54Aux

open Polynomial Module

theorem fiber_card {M N : Type} [AddCommGroup M] [Module (ZMod 2) M] [Fintype M] [DecidableEq M]
    [AddCommGroup N] [Module (ZMod 2) N] [DecidableEq N] (L : M →ₗ[ZMod 2] N) (v : N) :
    (Finset.univ.filter (fun b => v + L b = 0)).card * 2 ^ (finrank (ZMod 2) (LinearMap.range L))
      ≤ Fintype.card M := by
  classical
  have hM : Fintype.card M = 2 ^ finrank (ZMod 2) M := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hK : Nat.card (LinearMap.ker L) = 2 ^ finrank (ZMod 2) (LinearMap.ker L) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  by_cases h : ∃ b0, v + L b0 = 0
  · obtain ⟨b0, hb0⟩ := h
    have hker : Nat.card (LinearMap.ker L) = (Finset.univ.filter (fun c => L c = 0)).card := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      rfl
    have h1 : (Finset.univ.filter (fun b => v + L b = 0)).card ≤
        (Finset.univ.filter (fun c => L c = 0)).card := by
      refine Finset.card_le_card_of_injOn (fun b => b - b0) ?_ ?_
      · intro b hb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
        rw [map_sub]
        have : L b = L b0 := by
          have := hb.trans hb0.symm
          exact add_left_cancel this
        rw [this, sub_self]
      · intro b _ c _ hbc
        simpa using hbc
    rw [hM, ← hrk, pow_add, mul_comm (2 ^ finrank (ZMod 2) (LinearMap.range L))]
    rw [← hK, hker]
    exact Nat.mul_le_mul_right _ h1
  · push Not at h
    have : (Finset.univ.filter (fun b => v + L b = 0)) = ∅ := by
      ext b; simp [h b]
    rw [this]; simp

theorem card_le_finrank_of_degrees {K : Type} [Field K]
    (W : Submodule K K[X]) [FiniteDimensional K W] (E : Finset ℕ)
    (hE : ∀ e ∈ E, ∃ w ∈ W, w ≠ 0 ∧ w.natDegree = e) : E.card ≤ finrank K W := by
  classical
  choose f hfW hf0 hfd using hE
  let g : E → W := fun e => ⟨f e.1 e.2, hfW e.1 e.2⟩
  have hli : LinearIndependent K g := by
    apply LinearIndependent.of_comp W.subtype
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨e0, he0⟩ := hne
    have hS : (Finset.univ.filter (fun e : E => c e ≠ 0)).Nonempty := ⟨e0, by simp [he0]⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun e : E => e.1) hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hcoeff := congrArg (fun p : K[X] => p.coeff m.1) hc
    simp only [Function.comp_apply, Submodule.subtype_apply, finsetSum_coeff, coeff_smul,
      smul_eq_mul, coeff_zero] at hcoeff
    rw [Finset.sum_eq_single m] at hcoeff
    · have hlc : (f m.1 m.2).coeff m.1 ≠ 0 := by
        have h2 : (f m.1 m.2).coeff (f m.1 m.2).natDegree ≠ 0 :=
          mt leadingCoeff_eq_zero.mp (hf0 m.1 m.2)
        rwa [hfd m.1 m.2] at h2
      exact mul_ne_zero hm hlc hcoeff
    · intro e _ hem
      by_cases hce : c e = 0
      · simp [hce]
      · have hle := hmax e (by simp [hce])
        have hlt : e.1 < m.1 := lt_of_le_of_ne hle (fun h => hem (Subtype.ext h))
        have : (f e.1 e.2).coeff m.1 = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [hfd e.1 e.2]; exact hlt
        simp [g, this]
    · simp
  have := hli.fintype_card_le_finrank
  simpa using this

open Classical in
theorem finrank_le_degset {K : Type} [Field K]
    (W : Submodule K K[X]) [FiniteDimensional K W] (n : ℕ)
    (hW : ∀ w ∈ W, ∀ k, n ≤ k → w.coeff k = 0) :
    finrank K W ≤ ((Finset.range n).filter (fun d => ∃ w ∈ W, w ≠ 0 ∧ w.natDegree = d)).card := by
  classical
  set A := (Finset.range n).filter (fun d => ∃ w ∈ W, w ≠ 0 ∧ w.natDegree = d) with hA
  let Θ : W →ₗ[K] (A → K) := LinearMap.pi (fun a : A => (Polynomial.lcoeff K a.1).comp W.subtype)
  have hinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    have hw0 : (w : K[X]) ≠ 0 := fun h => hne (Subtype.ext h)
    have hdeg : (w : K[X]).natDegree < n := by
      by_contra hn
      push Not at hn
      exact (mt leadingCoeff_eq_zero.mp hw0) (hW w w.2 _ hn)
    have hmem : (w : K[X]).natDegree ∈ A := by
      rw [hA, Finset.mem_filter, Finset.mem_range]
      exact ⟨hdeg, w, w.2, hw0, rfl⟩
    have := congrFun hw ⟨_, hmem⟩
    simp only [Θ, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.subtype_apply, lcoeff_apply, Pi.zero_apply] at this
    exact (mt leadingCoeff_eq_zero.mp hw0) this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at this
  simpa using this


open Classical in
theorem span_card_le {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (S : Submodule (ZMod 2) V) :
    (Finset.univ.filter (fun x => x ∈ S)).card = 2 ^ finrank (ZMod 2) S := by
  classical
  have hK : Nat.card S = 2 ^ finrank (ZMod 2) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [← hK, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

theorem exists_spanning {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (u h : ℕ) (a : Fin u → V)
    (ha : finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range a)) < h) :
    ∃ β : Fin h → V, ∀ ℓ, a ℓ ∈ Submodule.span (ZMod 2) (Set.range β) := by
  classical
  set S := Submodule.span (ZMod 2) (Set.range a) with hS
  set r := finrank (ZMod 2) S with hr
  let b := Module.finBasis (ZMod 2) S
  refine ⟨fun i => if hi : i.1 < r then (b ⟨i.1, hi⟩ : V) else 0, ?_⟩
  intro ℓ
  have hmem : a ℓ ∈ S := Submodule.subset_span ⟨ℓ, rfl⟩
  have hsum := b.sum_repr ⟨a ℓ, hmem⟩
  have hval := congrArg Subtype.val hsum
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
  rw [← hval]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  refine ⟨⟨i.1, lt_of_lt_of_le i.2 ha.le⟩, ?_⟩
  have hi : i.1 < r := i.2
  simp [hi]

theorem bad_count {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (u h : ℕ) :
    (Finset.univ.filter (fun a : Fin u → V =>
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range a)) < h)).card ≤
      (Fintype.card V) ^ h * (2 ^ h) ^ u := by
  classical
  have hsub : (Finset.univ.filter (fun a : Fin u → V =>
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range a)) < h)) ⊆
      Finset.univ.biUnion (fun β : Fin h → V => Finset.univ.filter
        (fun a : Fin u → V => ∀ ℓ, a ℓ ∈ Submodule.span (ZMod 2) (Set.range β))) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨β, hβ⟩ := exists_spanning u h a ha
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨β, hβ⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hb : ∀ β : Fin h → V, (Finset.univ.filter
        (fun a : Fin u → V => ∀ ℓ, a ℓ ∈ Submodule.span (ZMod 2) (Set.range β))).card ≤ (2 ^ h) ^ u := by
    intro β
    have heq : (Finset.univ.filter
        (fun a : Fin u → V => ∀ ℓ, a ℓ ∈ Submodule.span (ZMod 2) (Set.range β))) =
        Fintype.piFinset (fun _ : Fin u =>
          Finset.univ.filter (fun x => x ∈ Submodule.span (ZMod 2) (Set.range β))) := by
      ext a; simp [Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [span_card_le]
    apply Nat.pow_le_pow_left
    apply Nat.pow_le_pow_right (by norm_num)
    have := finrank_range_le_card (R := ZMod 2) β
    simpa [Set.finrank] using this
  calc ∑ β : Fin h → V, (Finset.univ.filter
        (fun a : Fin u → V => ∀ ℓ, a ℓ ∈ Submodule.span (ZMod 2) (Set.range β))).card
      ≤ ∑ _β : Fin h → V, (2 ^ h) ^ u := Finset.sum_le_sum (fun β _ => hb β)
    _ = (Fintype.card V) ^ h * (2 ^ h) ^ u := by
      simp [Finset.sum_const]

end ParityBarrier563.Trilinear.L54Aux



open ParityBarrier563.Trilinear

namespace ParityBarrier563.Trilinear.L54Aux

def Scount (n : ℕ) (a : Fin (2 * n - 1) → Bool) (w : SliceVar n → Bool) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (if a ⟨i.val + j.val, by omega⟩ && w (Sum.inl i) && w (Sum.inr j) then 1 else 0)

theorem sgn_slice (n : ℕ) (a : Fin (2 * n - 1) → Bool) (w : SliceVar n → Bool) :
    sgn (slice n a) w = -(-1 : ℝ) ^ (Scount n a w) := by
  unfold sgn ind slice trilinear Scount
  rcases Nat.even_or_odd (∑ i : Fin n, ∑ j : Fin n,
    (if a ⟨i.val + j.val, by omega⟩ && w (Sum.inl i) && w (Sum.inr j) then 1 else 0)) with h | h
  · have h2 : ¬ ((∑ i : Fin n, ∑ j : Fin n,
      (if a ⟨i.val + j.val, by omega⟩ && w (Sum.inl i) && w (Sum.inr j) then 1 else 0)) % 2 = 1) := by
      rw [Nat.even_iff] at h; omega
    simp only [h2, decide_false, Bool.false_eq_true, if_false, h.neg_one_pow]
    norm_num
  · have h2 : ((∑ i : Fin n, ∑ j : Fin n,
      (if a ⟨i.val + j.val, by omega⟩ && w (Sum.inl i) && w (Sum.inr j) then 1 else 0)) % 2 = 1) := by
      rw [Nat.odd_iff] at h; omega
    simp only [h2, decide_true, if_true, h.neg_one_pow]
    norm_num

def Nk (n u : ℕ) (w : Fin u → SliceVar n → Bool) (k : ℕ) : ℕ :=
  ∑ ℓ : Fin u, ∑ i : Fin n, ∑ j : Fin n,
    (if (i : ℕ) + j = k ∧ w ℓ (Sum.inl i) = true ∧ w ℓ (Sum.inr j) = true then 1 else 0)

theorem sum_Scount (n u : ℕ) (a : Fin (2 * n - 1) → Bool) (w : Fin u → SliceVar n → Bool) :
    ∑ ℓ, Scount n a (w ℓ) = ∑ k : Fin (2 * n - 1), (if a k then Nk n u w k else 0) := by
  unfold Scount Nk
  have hk : ∀ k : Fin (2 * n - 1), (if a k then (∑ ℓ : Fin u, ∑ i : Fin n, ∑ j : Fin n,
      (if (i : ℕ) + j = k ∧ w ℓ (Sum.inl i) = true ∧ w ℓ (Sum.inr j) = true then 1 else 0)) else 0)
      = ∑ ℓ : Fin u, ∑ i : Fin n, ∑ j : Fin n,
        (if a k = true ∧ (i : ℕ) + j = k ∧ w ℓ (Sum.inl i) = true ∧ w ℓ (Sum.inr j) = true
          then 1 else 0) := by
    intro k
    by_cases hak : a k = true
    · simp [hak]
    · simp [hak]
  simp_rw [hk]
  have swap : ∀ f : Fin (2 * n - 1) → Fin u → Fin n → Fin n → ℕ,
      ∑ k, ∑ ℓ, ∑ i, ∑ j, f k ℓ i j = ∑ ℓ, ∑ i, ∑ j, ∑ k, f k ℓ i j := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
  rw [swap]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (⟨i.val + j.val, by omega⟩ : Fin (2 * n - 1))]
  · by_cases h1 : a ⟨i.val + j.val, by omega⟩ = true <;>
      by_cases h2 : w ℓ (Sum.inl i) = true <;> by_cases h3 : w ℓ (Sum.inr j) = true <;> simp [h1, h2, h3]
  · intro k _ hk
    have : ¬ ((i : ℕ) + j = k) := fun h => hk (Fin.ext h.symm)
    simp [this]
  · simp

theorem avg_prod_sgn (n u : ℕ) (hev : Even u) (w : Fin u → SliceVar n → Bool) :
    avg (fun a : Fin (2 * n - 1) → Bool => ∏ ℓ, sgn (slice n a) (w ℓ)) =
      if ∀ k : Fin (2 * n - 1), Even (Nk n u w k) then 1 else 0 := by
  have h1 : ∀ a : Fin (2 * n - 1) → Bool, ∏ ℓ, sgn (slice n a) (w ℓ) =
      ∏ k : Fin (2 * n - 1), (-1 : ℝ) ^ (if a k then Nk n u w k else 0) := by
    intro a
    simp_rw [sgn_slice]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hev.neg_one_pow, one_mul,
      Finset.prod_pow_eq_pow_sum, sum_Scount, Finset.prod_pow_eq_pow_sum]
  unfold avg
  simp_rw [h1]
  have h2 : ∑ a : Fin (2 * n - 1) → Bool, ∏ k : Fin (2 * n - 1),
      (-1 : ℝ) ^ (if a k then Nk n u w k else 0) =
      ∏ k : Fin (2 * n - 1), ∑ b : Bool, (-1 : ℝ) ^ (if b then Nk n u w k else 0) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h2]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, pow_zero]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  split_ifs with h
  · have : ∀ k : Fin (2 * n - 1), (-1 : ℝ) ^ Nk n u w k + 1 = 2 := by
      intro k; rw [(h k).neg_one_pow]; norm_num
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    exact div_self (by positivity)
  · push Not at h
    obtain ⟨k, hk⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ k)]
    · simp
    · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow]; norm_num


theorem moment_le (n u : ℕ) (ρ : Restriction (SliceVar n)) (J : (Live ρ → Bool) → ℝ)
    (hev : Even u) (hJ : ∀ z, J z ∈ Set.Icc (-1 : ℝ) 1) :
    avg (fun a : Fin (2 * n - 1) → Bool =>
        (avg (fun z => restrict ρ (sgn (slice n a)) z * J z)) ^ u) ≤
      ((Finset.univ.filter (fun t : Fin u → (Live ρ → Bool) =>
          ∀ k : Fin (2 * n - 1), Even (Nk n u (fun ℓ => fill ρ (t ℓ)) k))).card : ℝ) /
        (Fintype.card (Live ρ → Bool) : ℝ) ^ u := by
  classical
  set cZ := (Fintype.card (Live ρ → Bool) : ℝ) with hcZ
  set cA := (Fintype.card (Fin (2 * n - 1) → Bool) : ℝ) with hcA
  have hcZpos : 0 < cZ := by rw [hcZ]; exact_mod_cast Fintype.card_pos
  have hcApos : 0 < cA := by rw [hcA]; exact_mod_cast Fintype.card_pos
  set G : (Fin (2 * n - 1) → Bool) → (Fin u → (Live ρ → Bool)) → ℝ :=
    fun a t => ∏ ℓ, restrict ρ (sgn (slice n a)) (t ℓ) with hG
  set Q : (Fin u → (Live ρ → Bool)) → ℝ := fun t => ∏ ℓ, J (t ℓ) with hQ
  have hpow : ∀ a : Fin (2 * n - 1) → Bool,
      (avg (fun z => restrict ρ (sgn (slice n a)) z * J z)) ^ u =
        (∑ t : Fin u → (Live ρ → Bool), G a t * Q t) / cZ ^ u := by
    intro a
    unfold avg
    rw [div_pow, Finset.sum_pow']
    congr 1
    rw [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hG, hQ]
    simp only
    rw [Finset.prod_mul_distrib]
  have hcond : ∀ t : Fin u → (Live ρ → Bool), avg (fun a => G a t) =
      if ∀ k : Fin (2 * n - 1), Even (Nk n u (fun ℓ => fill ρ (t ℓ)) k) then 1 else 0 := by
    intro t
    exact avg_prod_sgn n u hev (fun ℓ => fill ρ (t ℓ))
  have hQle : ∀ t, Q t ≤ 1 := by
    intro t
    have h1 : |Q t| ≤ 1 := by
      rw [hQ]; simp only
      rw [Finset.abs_prod]
      apply Finset.prod_le_one (fun ℓ _ => abs_nonneg _)
      intro ℓ _
      exact abs_le.mpr ⟨(hJ (t ℓ)).1, (hJ (t ℓ)).2⟩
    exact (le_abs_self _).trans h1
  have hLHS : avg (fun a : Fin (2 * n - 1) → Bool =>
        (avg (fun z => restrict ρ (sgn (slice n a)) z * J z)) ^ u) =
      (∑ t : Fin u → (Live ρ → Bool), Q t * avg (fun a => G a t)) / cZ ^ u := by
    simp_rw [hpow]
    unfold avg
    rw [← hcA, ← Finset.sum_div, Finset.sum_comm, div_right_comm]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.sum_mul, mul_comm, mul_div_assoc]
  rw [hLHS]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum (fun t _ => ?_)
  rw [hcond t]
  split_ifs
  · simpa using hQle t
  · simp

end ParityBarrier563.Trilinear.L54Aux



open ParityBarrier563.Trilinear Polynomial Module
open scoped Pointwise

namespace ParityBarrier563.Trilinear.L54Aux

def bk (c : Bool) : ZMod 2 := if c then 1 else 0

abbrev LXt {n : ℕ} (ρ : Restriction (SliceVar n)) := {i : Fin n // ρ (Sum.inl i) = none}
abbrev LYt {n : ℕ} (ρ : Restriction (SliceVar n)) := {j : Fin n // ρ (Sum.inr j) = none}

def xv {n : ℕ} (ρ : Restriction (SliceVar n)) (a : LXt ρ → ZMod 2) (i : Fin n) : ZMod 2 :=
  if h : ρ (Sum.inl i) = none then a ⟨i, h⟩ else bk ((ρ (Sum.inl i)).getD false)

def yv {n : ℕ} (ρ : Restriction (SliceVar n)) (b : LYt ρ → ZMod 2) (j : Fin n) : ZMod 2 :=
  if h : ρ (Sum.inr j) = none then b ⟨j, h⟩ else bk ((ρ (Sum.inr j)).getD false)

noncomputable def Xp {n : ℕ} (ρ : Restriction (SliceVar n)) (a : LXt ρ → ZMod 2) : (ZMod 2)[X] :=
  ∑ i : Fin n, C (xv ρ a i) * X ^ (i : ℕ)

noncomputable def Yp {n : ℕ} (ρ : Restriction (SliceVar n)) (b : LYt ρ → ZMod 2) : (ZMod 2)[X] :=
  ∑ j : Fin n, C (yv ρ b j) * X ^ (j : ℕ)

def ax {n : ℕ} (ρ : Restriction (SliceVar n)) (z : Live ρ → Bool) : LXt ρ → ZMod 2 :=
  fun i => bk (z ⟨Sum.inl i.1, i.2⟩)

def ay {n : ℕ} (ρ : Restriction (SliceVar n)) (z : Live ρ → Bool) : LYt ρ → ZMod 2 :=
  fun j => bk (z ⟨Sum.inr j.1, j.2⟩)

theorem fill_inl {n : ℕ} (ρ : Restriction (SliceVar n)) (z : Live ρ → Bool) (i : Fin n) :
    bk (fill ρ z (Sum.inl i)) = xv ρ (ax ρ z) i := by
  unfold fill xv ax
  split
  · rename_i h; simp [h]
  · rename_i c h; simp [h]

theorem fill_inr {n : ℕ} (ρ : Restriction (SliceVar n)) (z : Live ρ → Bool) (j : Fin n) :
    bk (fill ρ z (Sum.inr j)) = yv ρ (ay ρ z) j := by
  unfold fill yv ay
  split
  · rename_i h; simp [h]
  · rename_i c h; simp [h]

theorem coeff_XpYp {n : ℕ} (ρ : Restriction (SliceVar n)) (a : LXt ρ → ZMod 2)
    (b : LYt ρ → ZMod 2) (k : ℕ) :
    (Xp ρ a * Yp ρ b).coeff k =
      ∑ i : Fin n, ∑ j : Fin n, if k = (i : ℕ) + j then xv ρ a i * yv ρ b j else 0 := by
  unfold Xp Yp
  rw [Finset.sum_mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : C (xv ρ a i) * X ^ (i : ℕ) * (C (yv ρ b j) * X ^ (j : ℕ)) =
      C (xv ρ a i * yv ρ b j) * X ^ ((i : ℕ) + j) := by
    rw [C_mul, pow_add]; ring
  rw [this, coeff_C_mul_X_pow]

theorem cond_imp {n u : ℕ} (ρ : Restriction (SliceVar n)) (t : Fin u → (Live ρ → Bool))
    (h : ∀ k : Fin (2 * n - 1), Even (Nk n u (fun ℓ => fill ρ (t ℓ)) k)) :
    ∑ ℓ, Xp ρ (ax ρ (t ℓ)) * Yp ρ (ay ρ (t ℓ)) = 0 := by
  ext k
  rw [coeff_zero, finsetSum_coeff]
  simp_rw [coeff_XpYp]
  by_cases hk : k < 2 * n - 1
  · have hc := (ZMod.natCast_eq_zero_iff_even).mpr (h ⟨k, hk⟩)
    refine Eq.trans ?_ hc
    unfold Nk
    push_cast
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← fill_inl, ← fill_inr]
    by_cases h1 : k = (i : ℕ) + j
    · subst h1
      cases h2 : fill ρ (t ℓ) (Sum.inl i) <;> cases h3 : fill ρ (t ℓ) (Sum.inr j) <;> simp [bk]
    · have h1'' : ¬ ((i : ℕ) + j = k) := fun h => h1 h.symm
      simp [h1, h1'']
  · refine Finset.sum_eq_zero (fun ℓ _ => Finset.sum_eq_zero (fun i _ =>
      Finset.sum_eq_zero (fun j _ => ?_)))
    have : k ≠ (i : ℕ) + j := by have := i.2; have := j.2; omega
    simp [this]


noncomputable def Lin {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    (Fin u → LYt ρ → ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] where
  toFun β := ∑ ℓ, ∑ j : LYt ρ, β ℓ j • (X ^ (j.1 : ℕ) * Xp ρ (α ℓ))
  map_add' β β' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c β := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem Lin_apply {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2)
    (β : Fin u → LYt ρ → ZMod 2) :
    Lin ρ α β = ∑ ℓ, ∑ j : LYt ρ, β ℓ j • (X ^ (j.1 : ℕ) * Xp ρ (α ℓ)) := rfl

theorem Yp_split {n : ℕ} (ρ : Restriction (SliceVar n)) (b : LYt ρ → ZMod 2) :
    Yp ρ b = Yp ρ 0 + ∑ j : LYt ρ, C (b j) * X ^ (j.1 : ℕ) := by
  classical
  unfold Yp
  have h1 : ∀ j : Fin n, C (yv ρ b j) * X ^ (j : ℕ) = C (yv ρ 0 j) * X ^ (j : ℕ) +
      (if h : ρ (Sum.inr j) = none then C (b ⟨j, h⟩) * X ^ (j : ℕ) else 0) := by
    intro j
    unfold yv
    split_ifs with h
    · simp
    · simp
  simp_rw [h1]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin n => ρ (Sum.inr j) = none)]
  have h2 : ∑ j : {j : Fin n // ¬ ρ (Sum.inr j) = none},
      (if h : ρ (Sum.inr j.1) = none then C (b ⟨j.1, h⟩) * X ^ (j.1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [dif_neg j.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dif_pos j.2]

theorem P_eq {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2)
    (β : Fin u → LYt ρ → ZMod 2) :
    ∑ ℓ, Xp ρ (α ℓ) * Yp ρ (β ℓ) = (∑ ℓ, Xp ρ (α ℓ) * Yp ρ 0) + Lin ρ α β := by
  rw [Lin_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  rw [Yp_split ρ (β ℓ), mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_eq_C_mul]; ring

theorem fiber_bound {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    (Finset.univ.filter (fun β : Fin u → LYt ρ → ZMod 2 =>
        ∑ ℓ, Xp ρ (α ℓ) * Yp ρ (β ℓ) = 0)).card *
      2 ^ (finrank (ZMod 2) (LinearMap.range (Lin ρ α))) ≤
      Fintype.card (Fin u → LYt ρ → ZMod 2) := by
  classical
  have := fiber_card (Lin ρ α) (∑ ℓ, Xp ρ (α ℓ) * Yp ρ 0)
  convert this using 3
  ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [P_eq]

noncomputable def Wsp {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    Submodule (ZMod 2) (ZMod 2)[X] :=
  Submodule.span (ZMod 2) (Set.range (fun ℓ => Xp ρ (α ℓ)))

instance Wsp_fd {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    FiniteDimensional (ZMod 2) (Wsp ρ α) :=
  FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range _)

open Classical in
noncomputable def Aset {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    Finset ℕ :=
  (Finset.range n).filter (fun d => ∃ w ∈ Wsp ρ α, w ≠ 0 ∧ w.natDegree = d)

theorem Xp_coeff_high {n : ℕ} (ρ : Restriction (SliceVar n)) (a : LXt ρ → ZMod 2) (k : ℕ)
    (hk : n ≤ k) : (Xp ρ a).coeff k = 0 := by
  unfold Xp
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [coeff_C_mul_X_pow]
  have : k ≠ (i : ℕ) := by have := i.2; omega
  simp [this]

theorem Wsp_coeff_high {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    ∀ w ∈ Wsp ρ α, ∀ k, n ≤ k → w.coeff k = 0 := by
  intro w hw k hk
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ℓ, rfl⟩ := hx
    exact Xp_coeff_high ρ (α ℓ) k hk
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem Aset_card_le {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    (Aset ρ α).card ≤ u := by
  classical
  have h1 : (Aset ρ α).card ≤ finrank (ZMod 2) (Wsp ρ α) := by
    apply card_le_finrank_of_degrees
    intro e he
    unfold Aset at he
    rw [Finset.mem_filter] at he
    exact he.2
  have h2 := finrank_range_le_card (R := ZMod 2) (fun ℓ => Xp ρ (α ℓ))
  simp only [Fintype.card_fin] at h2
  exact h1.trans h2

theorem rank_le_Aset {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range α)) ≤ (Aset ρ α).card := by
  classical
  let P : (ZMod 2)[X] →ₗ[ZMod 2] (LXt ρ → ZMod 2) :=
    LinearMap.pi (fun i : LXt ρ => Polynomial.lcoeff (ZMod 2) (i.1 : ℕ))
  have hP : ∀ a : LXt ρ → ZMod 2, P (Xp ρ a) = a := by
    intro a
    funext i
    simp only [P, LinearMap.pi_apply, lcoeff_apply]
    unfold Xp
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single i.1]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
      unfold xv
      rw [dif_pos i.2]
    · intro j _ hj
      rw [coeff_C_mul_X_pow]
      have : (i.1 : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h).symm
      simp [this]
    · simp
  have hmap : (Wsp ρ α).map P = Submodule.span (ZMod 2) (Set.range α) := by
    unfold Wsp
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp [hP]
  have h1 := Submodule.finrank_map_le P (Wsp ρ α)
  rw [hmap] at h1
  have h2 := finrank_le_degset (Wsp ρ α) n (Wsp_coeff_high ρ α)
  refine h1.trans (h2.trans (le_of_eq ?_))
  unfold Aset
  congr

theorem range_degrees {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2) :
    ∀ e ∈ Aset ρ α + liveY ρ, ∃ r ∈ LinearMap.range (Lin ρ α), r ≠ 0 ∧ r.natDegree = e := by
  classical
  intro e he
  rw [Finset.mem_add] at he
  obtain ⟨x, hx, y, hy, rfl⟩ := he
  unfold Aset at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨_, w, hw, hw0, hwd⟩ := hx
  unfold liveY at hy
  rw [Finset.mem_image] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  rw [Finset.mem_filter] at hj
  have hmem : X ^ (j : ℕ) * w ∈ LinearMap.range (Lin ρ α) := by
    clear hw0 hwd
    induction hw using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨ℓ, rfl⟩ := hp
      refine ⟨Pi.single ℓ (Pi.single ⟨j, hj.2⟩ 1), ?_⟩
      rw [Lin_apply, Finset.sum_eq_single ℓ]
      · rw [Finset.sum_eq_single ⟨j, hj.2⟩]
        · simp
        · intro j' _ hj'
          simp [hj']
        · simp
      · intro ℓ' _ hℓ'
        simp [hℓ']
      · simp
    | zero => simp
    | add p q _ _ hp hq =>
      rw [mul_add]; exact Submodule.add_mem _ hp hq
    | smul c p _ hp =>
      rw [mul_smul_comm]; exact Submodule.smul_mem _ c hp
  refine ⟨X ^ (j : ℕ) * w, hmem, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hw0
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hw0, natDegree_X_pow, hwd, add_comm]


theorem card_filter_prod {A B : Type} [Fintype A] [Fintype B] (p : A → B → Prop)
    [∀ a b, Decidable (p a b)] :
    (Finset.univ.filter (fun q : A × B => p q.1 q.2)).card =
      ∑ a, (Finset.univ.filter (fun b => p a b)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.card_filter]

theorem card_fun_zmod (u : ℕ) (L : Type) [Fintype L] [DecidableEq L] :
    Fintype.card (Fin u → L → ZMod 2) = 2 ^ (u * Fintype.card L) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem good_fiber {n u : ℕ} (ρ : Restriction (SliceVar n)) (α : Fin u → LXt ρ → ZMod 2)
    (hTy : ∀ A ∈ (Finset.range n).powerset, A.card ≤ u →
      (A.card : ℝ) * (liveY ρ).card / 2 ≤ ((A + liveY ρ).card : ℝ))
    (h : ℕ) (hu : u = 2 * h)
    (hgood : h ≤ finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range α))) :
    ((Finset.univ.filter (fun β : Fin u → LYt ρ → ZMod 2 =>
        ∑ ℓ, Xp ρ (α ℓ) * Yp ρ (β ℓ) = 0)).card : ℝ) ≤
      (2 : ℝ) ^ (u * Fintype.card (LYt ρ)) * (2 : ℝ) ^ (-((u : ℝ) * (liveY ρ).card / 4)) := by
  classical
  have hfb := fiber_bound ρ α
  rw [card_fun_zmod] at hfb
  set fr := finrank (ZMod 2) (LinearMap.range (Lin ρ α)) with hfr
  have hA1 : (Aset ρ α + liveY ρ).card ≤ fr := card_le_finrank_of_degrees _ _ (range_degrees ρ α)
  have hA2 : h ≤ (Aset ρ α).card := hgood.trans (rank_le_Aset ρ α)
  have hA3 := hTy (Aset ρ α) (by
    rw [Finset.mem_powerset]; unfold Aset; exact Finset.filter_subset _ _) (Aset_card_le ρ α)
  have hfrR : (u : ℝ) * (liveY ρ).card / 4 ≤ (fr : ℝ) := by
    have h1 : ((Aset ρ α + liveY ρ).card : ℝ) ≤ fr := by exact_mod_cast hA1
    have h2 : (h : ℝ) ≤ (Aset ρ α).card := by exact_mod_cast hA2
    have h3 : (u : ℝ) = 2 * h := by exact_mod_cast hu
    have h4 : (0 : ℝ) ≤ (liveY ρ).card := by positivity
    rw [h3]
    nlinarith
  set c := (Finset.univ.filter (fun β : Fin u → LYt ρ → ZMod 2 =>
        ∑ ℓ, Xp ρ (α ℓ) * Yp ρ (β ℓ) = 0)).card with hc
  have hR : (c : ℝ) * (2 : ℝ) ^ fr ≤ (2 : ℝ) ^ (u * Fintype.card (LYt ρ)) := by
    exact_mod_cast hfb
  have hpos : (0 : ℝ) < (2 : ℝ) ^ fr := by positivity
  have hle : (c : ℝ) ≤ (2 : ℝ) ^ (u * Fintype.card (LYt ρ)) * (2 : ℝ) ^ (-(fr : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
    exact hR
  refine hle.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem core_count {n u : ℕ} (ρ : Restriction (SliceVar n)) (hev : Even u)
    (hTx : 2 * u ≤ Fintype.card (LXt ρ))
    (hTy : ∀ A ∈ (Finset.range n).powerset, A.card ≤ u →
      (A.card : ℝ) * (liveY ρ).card / 2 ≤ ((A + liveY ρ).card : ℝ)) :
    ((Finset.univ.filter (fun q : (Fin u → LXt ρ → ZMod 2) × (Fin u → LYt ρ → ZMod 2) =>
        ∑ ℓ, Xp ρ (q.1 ℓ) * Yp ρ (q.2 ℓ) = 0)).card : ℝ) ≤
      (2 : ℝ) ^ (u * Fintype.card (LXt ρ)) * (2 : ℝ) ^ (u * Fintype.card (LYt ρ)) *
        ((2 : ℝ) ^ (-((u : ℝ) * Fintype.card (LXt ρ) / 4)) +
          (2 : ℝ) ^ (-((u : ℝ) * (liveY ρ).card / 4))) := by
  classical
  obtain ⟨h, hu⟩ : ∃ h, u = 2 * h := ⟨u / 2, by rcases hev with ⟨k, hk⟩; omega⟩
  set nX := Fintype.card (LXt ρ) with hnX
  set nY := Fintype.card (LYt ρ) with hnY
  set cY : ℝ := (2 : ℝ) ^ (u * nY) with hcY
  set eY : ℝ := (2 : ℝ) ^ (-((u : ℝ) * (liveY ρ).card / 4)) with heY
  set bad := Finset.univ.filter (fun a : Fin u → (LXt ρ → ZMod 2) =>
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range a)) < h) with hbad
  rw [card_filter_prod (fun (a : Fin u → LXt ρ → ZMod 2) (b : Fin u → LYt ρ → ZMod 2) =>
    ∑ ℓ, Xp ρ (a ℓ) * Yp ρ (b ℓ) = 0)]
  push_cast
  have hfib : ∀ α : Fin u → LXt ρ → ZMod 2,
      ((Finset.univ.filter (fun β : Fin u → LYt ρ → ZMod 2 =>
        ∑ ℓ, Xp ρ (α ℓ) * Yp ρ (β ℓ) = 0)).card : ℝ) ≤
        cY * eY + (if α ∈ bad then cY else 0) := by
    intro α
    by_cases hα : α ∈ bad
    · rw [if_pos hα]
      have h1 : ((Finset.univ.filter (fun β : Fin u → LYt ρ → ZMod 2 =>
          ∑ ℓ, Xp ρ (α ℓ) * Yp ρ (β ℓ) = 0)).card : ℝ) ≤ cY := by
        rw [hcY]
        have := Finset.card_le_univ (Finset.univ.filter (fun β : Fin u → LYt ρ → ZMod 2 =>
          ∑ ℓ, Xp ρ (α ℓ) * Yp ρ (β ℓ) = 0))
        rw [card_fun_zmod] at this
        exact_mod_cast this
      have h2 : 0 ≤ cY * eY := by positivity
      linarith
    · rw [if_neg hα, add_zero]
      rw [hbad, Finset.mem_filter] at hα
      push Not at hα
      exact good_fiber ρ α hTy h hu (hα (Finset.mem_univ _))
  refine (Finset.sum_le_sum (fun α _ => hfib α)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_fun_zmod, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hbadc := bad_count (V := LXt ρ → ZMod 2) u h
  rw [← hbad, Fintype.card_fun, ZMod.card] at hbadc
  have hbadR : (bad.card : ℝ) ≤ (2 : ℝ) ^ (u * nX) * (2 : ℝ) ^ (-((u : ℝ) * nX / 4)) := by
    have h1 : (bad.card : ℝ) ≤ (2 : ℝ) ^ ((nX * h + h * u : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have : bad.card ≤ 2 ^ (nX * h + h * u) := by
        rw [pow_add, pow_mul, pow_mul]; exact hbadc
      exact_mod_cast this
    refine h1.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hx : (4 : ℝ) * h ≤ nX := by
      have : 4 * h ≤ nX := by omega
      exact_mod_cast this
    have hu' : (u : ℝ) = 2 * h := by exact_mod_cast hu
    push_cast
    rw [hu']
    have h0 : (0 : ℝ) ≤ h := by positivity
    nlinarith
  have hcYnn : 0 ≤ cY := by positivity
  have : (bad.card : ℝ) * cY ≤ (2 : ℝ) ^ (u * nX) * (2 : ℝ) ^ (-((u : ℝ) * nX / 4)) * cY :=
    mul_le_mul_of_nonneg_right hbadR hcYnn
  have hf : (Finset.univ.filter (fun a => a ∈ bad)) = bad := by ext; simp
  rw [hf, ← hnX]
  push_cast
  nlinarith [this]

end ParityBarrier563.Trilinear.L54Aux



open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.L54Aux
open scoped Pointwise

theorem solution (n u : ℕ) (ρ : Restriction (SliceVar n)) (J : (Live ρ → Bool) → ℝ)
    (hu : 2 ≤ u) (hev : Even u) (hTx : 2 * u ≤ (liveX ρ).card)
    (hTy : ∀ A ∈ (Finset.range n).powerset, A.card ≤ u →
      (A.card : ℝ) * (liveY ρ).card / 2 ≤ ((A + liveY ρ).card : ℝ))
    (hJ : ∀ z, J z ∈ Set.Icc (-1 : ℝ) 1) :
    avg (fun a : Fin (2 * n - 1) → Bool =>
        (avg (fun z => restrict ρ (sgn (slice n a)) z * J z)) ^ u) ≤
      (2 : ℝ) ^ (-((u : ℝ) * (liveX ρ).card / 4)) +
        (2 : ℝ) ^ (-((u : ℝ) * (liveY ρ).card / 4)) := by
  classical
  have hX : (liveX ρ).card = Fintype.card (LXt ρ) := by
    unfold liveX
    rw [Finset.card_image_of_injective _ Fin.val_injective, Fintype.card_subtype]
  have hY : (liveY ρ).card = Fintype.card (LYt ρ) := by
    unfold liveY
    rw [Finset.card_image_of_injective _ Fin.val_injective, Fintype.card_subtype]
  have hL : Fintype.card (Live ρ) = Fintype.card (LXt ρ) + Fintype.card (LYt ρ) := by
    rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  have step1 := moment_le n u ρ J hev hJ
  have hbk : Function.Injective bk := by
    intro x y hxy; cases x <;> cases y <;> simp_all [bk]
  have step2 : (Finset.univ.filter (fun t : Fin u → (Live ρ → Bool) =>
          ∀ k : Fin (2 * n - 1), Even (Nk n u (fun ℓ => fill ρ (t ℓ)) k))).card ≤
      (Finset.univ.filter (fun q : (Fin u → LXt ρ → ZMod 2) × (Fin u → LYt ρ → ZMod 2) =>
        ∑ ℓ, Xp ρ (q.1 ℓ) * Yp ρ (q.2 ℓ) = 0)).card := by
    refine Finset.card_le_card_of_injOn
      (fun t => ((fun ℓ => ax ρ (t ℓ)), (fun ℓ => ay ρ (t ℓ)))) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      exact cond_imp ρ t ht
    · intro t _ t' _ htt
      simp only [Prod.mk.injEq] at htt
      obtain ⟨h1, h2⟩ := htt
      funext ℓ v
      obtain ⟨s, hs⟩ := v
      cases s with
      | inl i =>
        have := congrFun (congrFun h1 ℓ) ⟨i, hs⟩
        exact hbk this
      | inr j =>
        have := congrFun (congrFun h2 ℓ) ⟨j, hs⟩
        exact hbk this
  have step3 := core_count ρ hev (by rw [← hX]; exact hTx) hTy
  have hcZ : (Fintype.card (Live ρ → Bool) : ℝ) ^ u =
      (2 : ℝ) ^ (u * Fintype.card (LXt ρ)) * (2 : ℝ) ^ (u * Fintype.card (LYt ρ)) := by
    rw [Fintype.card_fun, Fintype.card_bool, hL, ← pow_add]
    push_cast
    rw [← pow_mul]
    ring_nf
  refine step1.trans ?_
  rw [hcZ, div_le_iff₀ (by positivity)]
  have h2R : ((Finset.univ.filter (fun t : Fin u → (Live ρ → Bool) =>
          ∀ k : Fin (2 * n - 1), Even (Nk n u (fun ℓ => fill ρ (t ℓ)) k))).card : ℝ) ≤
      ((Finset.univ.filter (fun q : (Fin u → LXt ρ → ZMod 2) × (Fin u → LYt ρ → ZMod 2) =>
        ∑ ℓ, Xp ρ (q.1 ℓ) * Yp ρ (q.2 ℓ) = 0)).card : ℝ) := by exact_mod_cast step2
  refine h2R.trans (step3.trans (le_of_eq ?_))
  rw [hX]
  ring
