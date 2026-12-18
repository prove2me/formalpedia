-- Prove2me | solution 1 for GongMSD.construction_4_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:56:52.534012+00:00
-- url     : https://prove2.me/submissions/2b3d8ae6-80b9-482d-bfda-ffc672de9ba4

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C417

theorem two_eq_zero : (2 : BinField 2) = 0 := by
  have h11 : (1 : BinField 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem card_F4 : Fintype.card (BinField 2) = 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num

theorem pow_three_of_ne (x : BinField 2) (hx : x ≠ 0) : x ^ 3 = 1 := by
  have := FiniteField.pow_card_sub_one_eq_one x hx
  rwa [card_F4] at this

theorem sum_pow_all {K : Type*} [Field K] [Fintype K] (i : ℕ) (hi : 0 < i) :
    ∑ x : K, x ^ i = if (Fintype.card K - 1) ∣ i then -1 else 0 := by
  classical
  let φ : Kˣ ↪ K := ⟨fun x ↦ x, Units.val_injective⟩
  have h1 : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simp only [φ, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩; exact u.ne_zero
    · intro hx; exact ⟨Units.mk0 x hx, rfl⟩
  calc ∑ x : K, x ^ i = ∑ x ∈ Finset.univ \ {(0 : K)}, x ^ i := by
        rw [← Finset.sum_sdiff ({0} : Finset K).subset_univ, Finset.sum_singleton,
          zero_pow hi.ne', add_zero]
    _ = ∑ x : Kˣ, (x ^ i : K) := by simp [φ, ← h1, Finset.univ.sum_map φ]
    _ = _ := FiniteField.sum_pow_units K i

theorem sum_pow (n : ℕ) : ∑ x : BinField 2, x ^ n = if 0 < n ∧ 3 ∣ n then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, card_F4, lt_irrefl, false_and,
      if_false, nsmul_eq_mul, mul_one]
    rw [show ((4 : ℕ) : BinField 2) = 2 * 2 by norm_num, two_eq_zero, zero_mul]
  · rw [sum_pow_all n h, card_F4]
    have hneg : (-1 : BinField 2) = 1 := by
      rw [neg_eq_iff_add_eq_zero]; exact CharTwo.add_self_eq_zero 1
    by_cases h3 : 3 ∣ n
    · rw [if_pos (by simpa using h3), if_pos ⟨h, h3⟩, hneg]
    · rw [if_neg (by simpa using h3), if_neg (fun h' => h3 h'.2)]

/-- exponents of the rows of (4.17) -/
def ex : Fin 6 → ℕ × ℕ := ![(1, 1), (0, 3), (0, 2), (0, 1), (1, 0), (0, 0)]

theorem mat417_eq (a : Fin 6) (p : BinField 2 × BinField 2) :
    (mat417 (F := BinField 2)) a p = p.1 ^ (ex a).1 * p.2 ^ (ex a).2 := by
  fin_cases a <;> simp [mat417, ex]

theorem sum_mon (i j : ℕ) :
    ∑ p : BinField 2 × BinField 2, p.1 ^ i * p.2 ^ j =
      (if 0 < i ∧ 3 ∣ i then 1 else 0) * (if 0 < j ∧ 3 ∣ j then 1 else 0) := by
  rw [Fintype.sum_prod_type, ← sum_pow i, ← sum_pow j, Finset.sum_mul_sum]

theorem threeOrth_dec : ∀ a b c : Fin 6,
    ((0 < (ex a).1 + (ex b).1 + (ex c).1 ∧ 3 ∣ (ex a).1 + (ex b).1 + (ex c).1) ∧
      (0 < (ex a).2 + (ex b).2 + (ex c).2 ∧ 3 ∣ (ex a).2 + (ex b).2 + (ex c).2)) ↔
      (a = b ∧ b = c ∧ a.val < 1) := by
  decide

theorem threeOrth : ThreeOrth (mat417 (F := BinField 2)) 1 := by
  intro a b c
  have : ∀ p : BinField 2 × BinField 2, (mat417 (F := BinField 2)) a p * mat417 b p * mat417 c p =
      p.1 ^ ((ex a).1 + (ex b).1 + (ex c).1) * p.2 ^ ((ex a).2 + (ex b).2 + (ex c).2) := by
    intro p; simp only [mat417_eq]; ring
  simp only [this, sum_mon]
  rw [ite_zero_mul_ite_zero, one_mul]
  exact if_congr (threeOrth_dec a b c) rfl rfl

theorem logical_eq (p : BinField 2 × BinField 2) :
    (mat417 (F := BinField 2)) 0 p = concatLogical 2 ![p.2, p.1] := by
  simp [mat417, concatLogical, Fin.init]
  ring

theorem omega_facts (ω : BinField 2) (hω : ω ^ 2 = ω + 1) : ω ≠ 0 ∧ ω ≠ 1 := by
  constructor
  · intro h; rw [h] at hω; simp at hω
  · intro h; rw [h] at hω; norm_num at hω
    exact one_ne_zero (hω.trans two_eq_zero)

theorem xgen (ω : BinField 2) (hω : ω ^ 2 = ω + 1) : IsXGenerator (mat417 (F := BinField 2)) 1 := by
  refine ⟨le_refl _, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ p : BinField 2 × BinField 2,
      g 0 * (p.1 * p.2) + g 1 * p.2 ^ 3 + g 2 * p.2 ^ 2 + g 3 * p.2 + g 4 * p.1 + g 5 = 0 := by
    intro p
    have := congrFun hg p
    simp [Fin.sum_univ_six, mat417] at this
    linear_combination this
  have e1 := ev (0, 0)
  have e2 := ev (1, 0)
  have e3 := ev (0, 1)
  have e4 := ev (0, ω)
  have e5 := ev (0, ω ^ 2)
  have e6 := ev (1, 1)
  simp at e1 e2 e3 e4 e5 e6
  have h2 := two_eq_zero
  obtain ⟨hω0, hω1⟩ := omega_facts ω hω
  have g5 : g 5 = 0 := e1
  have g4 : g 4 = 0 := by rw [g5, add_zero] at e2; exact e2
  intro i
  fin_cases i <;> simp <;> grind


theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

abbrev F4 := BinField 2

theorem fiber_sum (v : F4 × F4 → F4) (h : F4 → F4) :
    ∑ p : F4 × F4, v p * h p.2 = ∑ c, h c * ∑ x, v (x, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem fiber_sum' (v : F4 × F4 → F4) (h : F4 → F4) :
    ∑ p : F4 × F4, v p * (p.1 * h p.2) = ∑ c, h c * ∑ x, v (x, c) * x := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem indicator_poly (c t : F4) : 1 + (c + t) ^ 3 = if c = t then 1 else 0 := by
  by_cases h : c = t
  · subst h; rw [if_pos rfl, CharTwo.add_self_eq_zero c]; ring
  · rw [if_neg h]
    have hne : c + t ≠ 0 := by
      intro h'; apply h
      rw [eq_neg_of_add_eq_zero_left h', CharTwo.neg_eq]
    rw [pow_three_of_ne _ hne]; exact CharTwo.add_self_eq_zero 1

theorem fiber_zero (v : F4 × F4 → F4) (h0 : ∑ p : F4 × F4, v p * p.2 ^ 0 = 0)
    (h1 : ∑ p : F4 × F4, v p * p.2 ^ 1 = 0) (h2 : ∑ p : F4 × F4, v p * p.2 ^ 2 = 0)
    (h3 : ∑ p : F4 × F4, v p * p.2 ^ 3 = 0) (t : F4) : ∑ x, v (x, t) = 0 := by
  rw [fiber_sum v (fun c => c ^ 0)] at h0
  rw [fiber_sum v (fun c => c ^ 1)] at h1
  rw [fiber_sum v (fun c => c ^ 2)] at h2
  rw [fiber_sum v (fun c => c ^ 3)] at h3
  have e : ∑ x, v (x, t) = ∑ c, (1 + (c + t) ^ 3) * ∑ x, v (x, c) := by
    simp only [indicator_poly, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  rw [e]
  have key : ∀ c : F4, (1 + (c + t) ^ 3) * ∑ x, v (x, c) =
      (1 + t ^ 3) * (c ^ 0 * ∑ x, v (x, c)) + t ^ 2 * (c ^ 1 * ∑ x, v (x, c)) +
        t * (c ^ 2 * ∑ x, v (x, c)) + c ^ 3 * ∑ x, v (x, c) := by
    intro c
    linear_combination (c ^ 2 * t + c * t ^ 2) * (∑ x, v (x, c)) * two_eq_zero
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h0, h1, h2, h3]; ring

theorem low (v : F4 × F4 → F4) (hS : IsOrthTo v (stabSpace (mat417 (F := F4)) 1))
    (hL : ¬ IsOrthTo v (rowSpace (mat417 (F := F4)))) : 4 ≤ hammingNorm v := by
  have hrow : ∀ a : Fin 6, 1 ≤ a.val → ∑ p, v p * (p.1 ^ (ex a).1 * p.2 ^ (ex a).2) = 0 := by
    intro a ha
    have := hS (mat417 a) (Submodule.subset_span ⟨a, ha, rfl⟩)
    simpa [dotProduct, mat417_eq] using this
  have h3 := hrow 1 (by decide)
  have h2 := hrow 2 (by decide)
  have h1 := hrow 3 (by decide)
  have hx := hrow 4 (by decide)
  have h0 := hrow 5 (by decide)
  simp only [ex, Matrix.cons_val, pow_zero, one_mul, mul_one, pow_one] at h3 h2 h1 hx h0
  have hxy : ∑ p : F4 × F4, v p * (p.1 * p.2) ≠ 0 := by
    intro h
    apply hL
    unfold rowSpace
    rw [orth_span]
    rintro _ ⟨a, rfl⟩
    by_cases ha : a = 0
    · subst ha; simpa [dotProduct, mat417] using h
    · have := hrow a (by
        rcases Nat.eq_zero_or_pos a.val with h' | h'
        · exact absurd (Fin.ext h') ha
        · exact h')
      simpa [dotProduct, mat417_eq] using this
  have hfib : ∀ t, ∑ x, v (x, t) = 0 := fiber_zero v (by simpa using h0) (by simpa using h1)
    (by simpa using h2) (by simpa using h3)
  set ψ : F4 → F4 := fun c => ∑ x, v (x, c) * x with hψ
  have hsumψ : ∑ c, ψ c = 0 := by
    have := fiber_sum' v (fun _ => 1)
    simp only [mul_one, one_mul] at this
    rw [← this]; exact hx
  have hsumcψ : ∑ c, c * ψ c ≠ 0 := by
    have := fiber_sum' v (fun c => c)
    rw [← this]; exact hxy
  obtain ⟨c1, -, hc1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumcψ
  have hψ1 : ψ c1 ≠ 0 := right_ne_zero_of_mul hc1
  obtain ⟨c2, hc21, hψ2⟩ : ∃ c2, c2 ≠ c1 ∧ ψ c2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hψ1
    rw [← hsumψ, Finset.sum_eq_single c1 (fun c _ hc => hcon c hc) (by simp)]
  have two_pts : ∀ c, ψ c ≠ 0 → ∃ x x', x ≠ x' ∧ v (x, c) ≠ 0 ∧ v (x', c) ≠ 0 := by
    intro c hc
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hvx : v (x, c) ≠ 0 := left_ne_zero_of_mul hx
    by_contra hcon
    push Not at hcon
    apply hvx
    rw [← hfib c, Finset.sum_eq_single x (fun x' _ hx' => by
      by_contra hv; exact hv (hcon x x' (Ne.symm hx') hvx)) (by simp)]
  obtain ⟨x1, x1', hx1, hv1, hv1'⟩ := two_pts c1 hψ1
  obtain ⟨x2, x2', hx2, hv2, hv2'⟩ := two_pts c2 hψ2
  let f : Fin 4 → F4 × F4 := ![(x1, c1), (x1', c1), (x2, c2), (x2', c2)]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 4)), f i ∈ Finset.univ.filter fun p => v p ≠ 0 := by
    intro i _
    fin_cases i <;> simp [f, hv1, hv1', hv2, hv2']
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin 4)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp [f, Prod.ext_iff] at hij ⊢ <;>
      first
        | exact absurd hij hx1 | exact absurd hij.symm hx1
        | exact absurd hij hx2 | exact absurd hij.symm hx2
        | exact absurd hij.2 hc21 | exact absurd hij.2.symm hc21
  have := Finset.card_le_card_of_injOn f hf hinj
  simpa [hammingNorm] using this


/-- the witness: the indicator of `{0,1}²` -/
def uu (x : F4) : F4 := (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0)

def v0 (p : F4 × F4) : F4 := uu p.1 * uu p.2

theorem uu_sum (i : ℕ) : ∑ x, uu x * x ^ i = (if i = 0 then 1 else 0) + 1 := by
  simp only [uu, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, one_pow]
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp
  · simp [h.ne', zero_pow h.ne']

theorem v0_dot (i j : ℕ) : ∑ p : F4 × F4, v0 p * (p.1 ^ i * p.2 ^ j) =
    ((if i = 0 then 1 else 0) + 1) * ((if j = 0 then 1 else 0) + 1) := by
  rw [← uu_sum i, ← uu_sum j, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [v0]; ring

theorem zdist : zDistance (mat417 (F := F4)) 1 = 4 := by
  have h11 : (1 : F4) + 1 = 0 := CharTwo.add_self_eq_zero 1
  unfold zDistance
  refine zdist_eq _ _ 4 low v0 ?_ ?_ ?_
  · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
    simp only [dotProduct, mat417_eq, v0_dot]
    fin_cases a <;> simp [ex] at ha ⊢ <;> simp [h11]
  · intro h
    have := h (mat417 0) (Submodule.subset_span ⟨0, rfl⟩)
    simp only [dotProduct, mat417_eq, v0_dot] at this
    simp [ex] at this
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun p => v0 p ≠ 0) ⊆ ({0, 1} : Finset F4) ×ˢ ({0, 1} : Finset F4) := by
      intro p hp
      have hp' : uu p.1 * uu p.2 ≠ 0 := by simpa [v0] using hp
      have hu : ∀ x, uu x ≠ 0 → x = 0 ∨ x = 1 := by
        intro x hx; by_contra hc; push Not at hc; apply hx; simp [uu, hc.1, hc.2]
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hu _ (left_ne_zero_of_mul hp'), hu _ (right_ne_zero_of_mul hp')⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    have := (Finset.card_le_two : ({0, 1} : Finset F4).card ≤ 2)
    nlinarith

/-! ### The concatenated stabilizer space -/

theorem concatStab_one (g : (Fin 1 → F4) → F4) : g ∈ concatStab 1 ↔ ∃ c : F4, g = fun _ => c := by
  constructor
  · intro hg
    rw [concatStab] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨g', hg', rfl⟩ | ⟨P, rfl⟩
      · rw [concatStab, Submodule.mem_bot] at hg'
        exact ⟨0, by funext x; simp [hg']⟩
      · exact ⟨1, by funext x; simp [Subsingleton.elim (Fin.init x) P]⟩
    | zero => exact ⟨0, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, rfl⟩
    | smul r x _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨r * a, rfl⟩
  · rintro ⟨c, rfl⟩
    have h1 : (fun _ : Fin 1 → F4 => (1 : F4)) ∈ concatStab 1 := by
      rw [concatStab]
      apply Submodule.subset_span
      right
      exact ⟨Fin.elim0, by funext x; simp [Subsingleton.elim (Fin.init x) Fin.elim0]⟩
    have := Submodule.smul_mem _ c h1
    convert this using 1; funext x; simp

theorem fun_P0_mem (h : F4 → F4) : (fun P : Fin 2 → F4 => h (P 0)) ∈ concatStab 2 := by
  have e : (fun P : Fin 2 → F4 => h (P 0)) =
      ∑ t : F4, h t • (fun P : Fin 2 → F4 => if Fin.init P = ![t] then (1 : F4) else 0) := by
    funext P
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hiff : ∀ t : F4, (Fin.init P = ![t]) ↔ P 0 = t := by
      intro t; constructor
      · intro h; have := congrFun h 0; simpa [Fin.init] using this
      · intro h; funext i; fin_cases i; simp [Fin.init, h]
    simp only [hiff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  rw [concatStab]
  exact Submodule.subset_span (Or.inr ⟨![t], rfl⟩)

theorem fun_P1_mem : (fun P : Fin 2 → F4 => P 1) ∈ concatStab 2 := by
  rw [concatStab]
  refine Submodule.subset_span (Or.inl ⟨fun _ => 1, (concatStab_one _).mpr ⟨1, rfl⟩, ?_⟩)
  funext P; simp [Fin.last]

theorem stab_iff (f : F4 × F4 → F4) :
    f ∈ stabSpace (mat417 (F := F4)) 1 ↔ (fun P : Fin 2 → F4 => f (P 1, P 0)) ∈ concatStab 2 := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      fin_cases a
      · simp at ha
      · exact fun_P0_mem (fun y => y ^ 3)
      · exact fun_P0_mem (fun y => y ^ 2)
      · exact fun_P0_mem (fun y => y)
      · exact fun_P1_mem
      · exact fun_P0_mem (fun _ => 1)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ r hx
  · intro hG
    let Ψ : ((Fin 2 → F4) → F4) → (F4 × F4 → F4) := fun G p => G ![p.2, p.1]
    have hΨ : ∀ G ∈ concatStab 2, Ψ G ∈ stabSpace (mat417 (F := F4)) 1 := by
      intro G hG'
      rw [concatStab] at hG'
      induction hG' using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨g, hg, rfl⟩ | ⟨P, rfl⟩
        · obtain ⟨c, rfl⟩ := (concatStab_one g).mp hg
          have e : Ψ (fun x => (fun _ => c) (Fin.init x) * x (Fin.last 1)) = c • mat417 4 := by
            funext p; simp [Ψ, mat417, Fin.last]
          rw [e]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨4, by decide, rfl⟩)
        · set t := P 0
          have e : Ψ (fun x => if Fin.init x = P then 1 else 0) =
              (1 + t ^ 3) • mat417 5 + t ^ 2 • mat417 3 + t • mat417 2 + mat417 1 := by
            funext p
            have hiff : (Fin.init ![p.2, p.1] = P) ↔ p.2 = t := by
              constructor
              · intro h; have := congrFun h 0; simpa [Fin.init, t] using this
              · intro h; funext i; fin_cases i; simp [Fin.init, h, t]
            simp only [Ψ, hiff]
            rw [← indicator_poly]
            simp [mat417]
            linear_combination (p.2 ^ 2 * t + p.2 * t ^ 2) * two_eq_zero
          rw [e]
          have m : ∀ a : Fin 6, 1 ≤ a.val → mat417 a ∈ stabSpace (mat417 (F := F4)) 1 :=
            fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (m 5 (by decide))) (Submodule.smul_mem _ _ (m 3 (by decide))))
            (Submodule.smul_mem _ _ (m 2 (by decide)))) (m 1 (by decide))
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
    have := hΨ _ hG
    convert this using 1
    funext p
    simp [Ψ]

end A19C417

open A19C417 in
theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat417 (F := BinField 2)) 1 ∧ ThreeOrth (mat417 (F := BinField 2)) 1 ∧
      zDistance (mat417 (F := BinField 2)) 1 = 4 ∧
      (∀ p : BinField 2 × BinField 2, mat417 0 p = concatLogical 2 ![p.2, p.1]) ∧
      ∀ f : BinField 2 × BinField 2 → BinField 2,
        f ∈ stabSpace (mat417 (F := BinField 2)) 1 ↔ (fun P : Fin 2 → BinField 2 => f (P 1, P 0)) ∈ concatStab 2 :=
  ⟨xgen ω hω, threeOrth, zdist, logical_eq, stab_iff⟩
