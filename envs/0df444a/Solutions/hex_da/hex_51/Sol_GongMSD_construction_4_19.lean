-- Prove2me | solution 1 for GongMSD.construction_4_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:17:27.904538+00:00
-- url     : https://prove2.me/submissions/0f6cf24d-91b8-402e-adf1-67bd9278cb5f

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C419

abbrev F4 := BinField 2

theorem two_eq_zero : (2 : F4) = 0 := by
  have h11 : (1 : F4) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num

theorem pow_four (x : F4) : x ^ 4 = x := by
  have := FiniteField.pow_card x
  rwa [card_F4] at this

/-! ### A computable model of `F_4`: `k ↦ (k mod 2) + (k div 2) ω` -/

def madd (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

def mmul (a b : Fin 4) : Fin 4 :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]] a b

def emb (ω : F4) : Fin 4 → F4 := ![0, 1, ω, ω + 1]

theorem emb_add (ω : F4) (a b : Fin 4) : emb ω (madd a b) = emb ω a + emb ω b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [madd, emb] <;> grind

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem emb_mul (a b : Fin 4) : emb ω (mmul a b) = emb ω a * emb ω b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [mmul, emb] <;> grind

theorem emb_inj : Function.Injective (emb ω) := by
  have h2 := two_eq_zero
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢ <;> grind

theorem emb_bij : Function.Bijective (emb ω) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj ω hω, by simp [card_F4]⟩

theorem embP_bij : Function.Bijective (fun q : Fin 4 × Fin 4 => (emb ω q.1, emb ω q.2)) :=
  (emb_bij ω hω).prodMap (emb_bij ω hω)

end

def mpow3 (a : Fin 4) : Fin 4 := mmul a (mmul a a)

/-- the rows of (73) in the model, at the point `q = (x, y)` (`2` is `ω`) -/
def rowm : Fin 5 → Fin 4 × Fin 4 → Fin 4 :=
  ![fun q => madd (mpow3 q.2) (mmul 2 (mpow3 q.1)), fun q => mmul q.1 q.2,
    fun q => q.1, fun q => q.2, fun _ => 1]

def msum4 (g : Fin 4 → Fin 4) : Fin 4 := madd (madd (madd (g 0) (g 1)) (g 2)) (g 3)

theorem emb_msum4 (ω : F4) (g : Fin 4 → Fin 4) : emb ω (msum4 g) = ∑ i, emb ω (g i) := by
  rw [msum4, emb_add, emb_add, emb_add, Fin.sum_univ_four]

/-- sums over `F_4²` are double model sums -/
theorem sum_F4sq (ω : F4) (hω : ω ^ 2 = ω + 1) (f : Fin 4 × Fin 4 → Fin 4) :
    ∑ q : Fin 4 × Fin 4, emb ω (f q) = emb ω (msum4 fun x => msum4 fun y => f (x, y)) := by
  rw [emb_msum4, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [emb_msum4]

theorem row_eq (ω : F4) (hω : ω ^ 2 = ω + 1) (a : Fin 5) (q : Fin 4 × Fin 4) :
    mat419 ω a (emb ω q.1, emb ω q.2) = emb ω (rowm a q) := by
  have e2 : emb ω 2 = ω := rfl
  fin_cases a
  · show emb ω q.2 ^ 3 + ω * emb ω q.1 ^ 3 = emb ω (madd (mpow3 q.2) (mmul 2 (mpow3 q.1)))
    simp only [mpow3, emb_mul ω hω, emb_add ω, e2]; ring
  · show emb ω q.1 * emb ω q.2 = emb ω (mmul q.1 q.2)
    rw [emb_mul ω hω]
  · rfl
  · rfl
  · rfl

theorem threeOrth_model : ∀ a b c : Fin 5,
    (msum4 fun x => msum4 fun y => mmul (mmul (rowm a (x, y)) (rowm b (x, y))) (rowm c (x, y))) =
      if a = b ∧ b = c ∧ a.val < 2 then 1 else 0 := by
  decide

theorem threeOrth (ω : F4) (hω : ω ^ 2 = ω + 1) : ThreeOrth (mat419 ω) 2 := by
  intro a b c
  rw [← (embP_bij ω hω).sum_comp (fun p => mat419 ω a p * mat419 ω b p * mat419 ω c p)]
  simp only [row_eq ω hω, ← emb_mul ω hω]
  rw [sum_F4sq ω hω, threeOrth_model]
  split_ifs <;> rfl

theorem omega_facts (ω : F4) (hω : ω ^ 2 = ω + 1) : ω ≠ 0 ∧ ω + 1 ≠ 0 := by
  constructor
  · intro h; rw [h] at hω; simp at hω
  · intro h
    have h' : ω = 1 := by
      have := eq_neg_of_add_eq_zero_left h; rwa [CharTwo.neg_eq] at this
    rw [h'] at hω; norm_num at hω
    exact one_ne_zero (hω.trans two_eq_zero)

theorem xgen (ω : F4) (hω : ω ^ 2 = ω + 1) : IsXGenerator (mat419 ω) 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ (q : Fin 4 × Fin 4) (V : Fin 5 → Fin 4), (fun a => rowm a q) = V →
      ∑ a, g a * emb ω (V a) = 0 := by
    intro q V hV
    have := congrFun hg (emb ω q.1, emb ω q.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row_eq ω hω] at this
    rw [← hV]; exact this
  have e1 := ev (0, 0) ![0, 0, 0, 0, 1] (by decide)
  have e2 := ev (1, 0) ![2, 0, 1, 0, 1] (by decide)
  have e3 := ev (0, 1) ![1, 0, 0, 1, 1] (by decide)
  have e4 := ev (0, 2) ![1, 0, 0, 2, 1] (by decide)
  have e5 := ev (1, 1) ![3, 1, 1, 1, 1] (by decide)
  simp [Fin.sum_univ_five, emb] at e1 e2 e3 e4 e5
  have h2 := two_eq_zero
  obtain ⟨hω0, hω1⟩ := omega_facts ω hω
  intro i
  fin_cases i <;> simp <;> grind


/-! ### Z-distance -/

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

theorem two_supp {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F] (i0 : ι) (v : ι → F)
    (h : hammingNorm v ≤ 2) : ∃ i j : ι, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  classical
  set s := Finset.univ.filter (fun i => v i ≠ 0) with hs
  have hc : s.card ≤ 2 := by
    have : hammingNorm v = s.card := by rw [hammingNorm]
    omega
  have key : ∀ k, k ∉ s → v k = 0 := by
    intro k hk; simpa [hs] using hk
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs
    exact ⟨i0, i0, fun k _ _ => key k (by simp [hcs])⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcs
    exact ⟨a, a, fun k hk _ => key k (by simp [ha, hk])⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hcs
    exact ⟨a, b, fun k hk hk' => key k (by simp [hab, hk, hk'])⟩

theorem affine_indep_model : ∀ p q : Fin 4 × Fin 4, p ≠ q → ∀ a b : Fin 4, madd a b = 0 →
    madd (mmul a p.1) (mmul b q.1) = 0 → madd (mmul a p.2) (mmul b q.2) = 0 → a = 0 ∧ b = 0 := by
  decide

/-- model coefficients of the weight-3 witness on `(0,0), (1,0), (ω,0)` -/
def cm (q : Fin 4 × Fin 4) : Fin 4 :=
  if q = (0, 0) then 3 else if q = (1, 0) then 2 else if q = (2, 0) then 1 else 0

theorem witness_model : ∀ a : Fin 5,
    (msum4 fun x => msum4 fun y => mmul (cm (x, y)) (rowm a (x, y))) = ![1, 0, 0, 0, 0] a := by
  decide

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem low (v : F4 × F4 → F4) (hS : IsOrthTo v (stabSpace (mat419 ω) 2))
    (hL : ¬ IsOrthTo v (rowSpace (mat419 ω))) : 3 ≤ hammingNorm v := by
  have hr : ∀ a : Fin 5, 2 ≤ a.val → ∑ p, v p * mat419 ω a p = 0 := by
    intro a ha
    simpa [dotProduct] using hS (mat419 ω a) (Submodule.subset_span ⟨a, ha, rfl⟩)
  have h1 : ∑ p : F4 × F4, v p * p.1 = 0 := by simpa [mat419] using hr 2 (by decide)
  have h2 : ∑ p : F4 × F4, v p * p.2 = 0 := by simpa [mat419] using hr 3 (by decide)
  have h0 : ∑ p : F4 × F4, v p = 0 := by simpa [mat419] using hr 4 (by decide)
  by_contra hlt
  push Not at hlt
  obtain ⟨p, q, hpq⟩ := two_supp (0, 0) v (by omega)
  obtain ⟨⟨x, y⟩, rfl⟩ := (embP_bij ω hω).2 p
  obtain ⟨⟨x', y'⟩, rfl⟩ := (embP_bij ω hω).2 q
  obtain ⟨a, ha⟩ := (emb_bij ω hω).2 (v (emb ω x, emb ω y))
  obtain ⟨b, hb⟩ := (emb_bij ω hω).2 (v (emb ω x', emb ω y'))
  have hv0 : v = 0 := by
    by_cases hpq' : (x, y) = (x', y')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq'
      rw [Fintype.sum_eq_single (emb ω x, emb ω y) (fun u hu => hpq u hu hu)] at h0
      funext u
      by_cases hu : u = (emb ω x, emb ω y)
      · rw [hu]; exact h0
      · exact hpq u hu hu
    · have hne : (emb ω x, emb ω y) ≠ (emb ω x', emb ω y') := fun h =>
        hpq' ((embP_bij ω hω).1 h)
      have hsum : ∀ f : F4 × F4 → F4, ∑ u, v u * f u =
          v (emb ω x, emb ω y) * f (emb ω x, emb ω y) + v (emb ω x', emb ω y') * f (emb ω x', emb ω y') := by
        intro f
        exact Fintype.sum_eq_add _ _ hne (fun u hu => by rw [hpq u hu.1 hu.2, zero_mul])
      have e0 := hsum (fun _ => 1); simp only [mul_one] at e0; rw [h0] at e0
      have e1 := hsum (fun u => u.1); rw [h1] at e1
      have e2 := hsum (fun u => u.2); rw [h2] at e2
      rw [← ha, ← hb] at e0 e1 e2
      simp only at e1 e2
      rw [← emb_add ω] at e0
      rw [← emb_mul ω hω, ← emb_mul ω hω, ← emb_add ω] at e1 e2
      have z0 : madd a b = 0 := emb_inj ω hω e0.symm
      have z1 : madd (mmul a x) (mmul b x') = 0 := emb_inj ω hω e1.symm
      have z2 : madd (mmul a y) (mmul b y') = 0 := emb_inj ω hω e2.symm
      obtain ⟨rfl, rfl⟩ := affine_indep_model (x, y) (x', y') hpq' a b z0 z1 z2
      funext u
      by_cases hu : u = (emb ω x, emb ω y)
      · rw [hu, ← ha]; rfl
      · by_cases hu' : u = (emb ω x', emb ω y')
        · rw [hu', ← hb]; rfl
        · exact hpq u hu hu'
  apply hL
  rw [hv0]; intro w _; simp

theorem zdist : zDistance (mat419 ω) 2 = 3 := by
  unfold zDistance
  let e := Equiv.ofBijective _ (embP_bij ω hω)
  let v0 : F4 × F4 → F4 := fun p => emb ω (cm (e.symm p))
  have hdot : ∀ a : Fin 5, v0 ⬝ᵥ mat419 ω a = emb ω (![1, 0, 0, 0, 0] a) := by
    intro a
    unfold dotProduct
    rw [← (embP_bij ω hω).sum_comp (fun p => v0 p * mat419 ω a p)]
    have hs : ∀ q, e.symm (emb ω q.1, emb ω q.2) = q := fun q => e.symm_apply_apply q
    simp only [v0, hs, row_eq ω hω, ← emb_mul ω hω]
    rw [sum_F4sq ω hω, witness_model]
  refine zdist_eq _ _ 3 (low ω hω) v0 ?_ ?_ ?_
  · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
    rw [hdot]
    fin_cases a <;> simp at ha ⊢ <;> rfl
  · intro h
    have := h (mat419 ω 0) (Submodule.subset_span ⟨0, rfl⟩)
    rw [hdot] at this
    exact one_ne_zero this
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun u => v0 u ≠ 0) ⊆
        ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)).image
          (fun q : Fin 4 × Fin 4 => (emb ω q.1, emb ω q.2)) := by
      intro u hu
      have hu' : v0 u ≠ 0 := by simpa using hu
      rw [Finset.mem_image]
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      by_contra hc
      apply hu'
      simp only [v0]
      have hcm : cm (e.symm u) = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [cm, hc.1, hc.2.1, hc.2.2]
      rw [hcm]; rfl
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    decide

end


/-! ### Maximality: no third logical row -/

theorem indicator_poly (c t : F4) : 1 + (c + t) ^ 3 = if c = t then 1 else 0 := by
  by_cases h : c = t
  · subst h; rw [if_pos rfl, CharTwo.add_self_eq_zero c]; ring
  · rw [if_neg h]
    have hne : c + t ≠ 0 := by
      intro h'; apply h
      rw [eq_neg_of_add_eq_zero_left h', CharTwo.neg_eq]
    have h3 : (c + t) ^ 3 = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one (c + t) hne
      rwa [card_F4] at this
    rw [h3]; exact CharTwo.add_self_eq_zero 1

theorem cube_model : ∀ d0 d1 d2 : Fin 4,
    (msum4 fun x => msum4 fun y => mpow3 (madd (madd d0 (mmul d1 x)) (mmul d2 y))) = 0 := by
  decide

theorem cube_affine (ω : F4) (hω : ω ^ 2 = ω + 1) (c0 c1 c2 : F4) :
    ∑ p : F4 × F4, (c0 + c1 * p.1 + c2 * p.2) ^ 3 = 0 := by
  obtain ⟨d0, rfl⟩ := (emb_bij ω hω).2 c0
  obtain ⟨d1, rfl⟩ := (emb_bij ω hω).2 c1
  obtain ⟨d2, rfl⟩ := (emb_bij ω hω).2 c2
  rw [← (embP_bij ω hω).sum_comp (fun p : F4 × F4 => (emb ω d0 + emb ω d1 * p.1 + emb ω d2 * p.2) ^ 3)]
  have : ∀ q : Fin 4 × Fin 4, (emb ω d0 + emb ω d1 * emb ω q.1 + emb ω d2 * emb ω q.2) ^ 3 =
      emb ω (mpow3 (madd (madd d0 (mmul d1 q.1)) (mmul d2 q.2))) := by
    intro q
    simp only [mpow3, emb_mul ω hω, emb_add ω]; ring
  simp only [this]
  rw [sum_F4sq ω hω, cube_model]; rfl

theorem maximal (ω : F4) (hω : ω ^ 2 = ω + 1) (v : F4 × F4 → F4) :
    ¬ ThreeOrth (mat419ext ω v) 3 := by
  intro h
  have h2 := two_eq_zero
  obtain ⟨hω0, hω1⟩ := omega_facts ω hω
  have m : ∀ a b : Fin 6, ¬ (a = 2 ∧ b = 2) →
      ∑ p, mat419ext ω v a p * mat419ext ω v b p * v p = 0 := by
    intro a b hab
    have := h a b 2
    rw [if_neg (by omega)] at this
    simpa [mat419ext] using this
  have hv3 : ∑ p, v p * v p * v p = 1 := by
    have := h 2 2 2
    simpa [mat419ext] using this
  -- the vanishing moments
  have M00 : ∑ p : F4 × F4, v p = 0 := by
    simpa [mat419ext, mat419] using m 5 5 (by decide)
  have M10 : ∑ p : F4 × F4, v p * p.1 = 0 := by
    have := m 3 5 (by decide); simp [mat419ext, mat419] at this
    rw [← this]; exact Finset.sum_congr rfl fun p _ => by ring
  have M01 : ∑ p : F4 × F4, v p * p.2 = 0 := by
    have := m 4 5 (by decide); simp [mat419ext, mat419] at this
    rw [← this]; exact Finset.sum_congr rfl fun p _ => by ring
  have M20 : ∑ p : F4 × F4, v p * p.1 ^ 2 = 0 := by
    have := m 3 3 (by decide); simp [mat419ext, mat419] at this
    rw [← this]; exact Finset.sum_congr rfl fun p _ => by ring
  have M11 : ∑ p : F4 × F4, v p * (p.1 * p.2) = 0 := by
    have := m 3 4 (by decide); simp [mat419ext, mat419] at this
    rw [← this]; exact Finset.sum_congr rfl fun p _ => by ring
  have M02 : ∑ p : F4 × F4, v p * p.2 ^ 2 = 0 := by
    have := m 4 4 (by decide); simp [mat419ext, mat419] at this
    rw [← this]; exact Finset.sum_congr rfl fun p _ => by ring
  have M21 : ∑ p : F4 × F4, v p * (p.1 ^ 2 * p.2) = 0 := by
    have := m 3 1 (by decide); simp [mat419ext, mat419] at this
    rw [← this]; exact Finset.sum_congr rfl fun p _ => by ring
  have M12 : ∑ p : F4 × F4, v p * (p.1 * p.2 ^ 2) = 0 := by
    have := m 4 1 (by decide); simp [mat419ext, mat419] at this
    rw [← this]; exact Finset.sum_congr rfl fun p _ => by ring
  have M22 : ∑ p : F4 × F4, v p * (p.1 ^ 2 * p.2 ^ 2) = 0 := by
    have := m 1 1 (by decide); simp [mat419ext, mat419] at this
    rw [← this]; exact Finset.sum_congr rfl fun p _ => by ring
  have A : ∑ p : F4 × F4, v p * p.2 ^ 3 + ω * ∑ p : F4 × F4, v p * p.1 ^ 3 = 0 := by
    have := m 0 5 (by decide); simp [mat419ext, mat419] at this
    rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have B : ∑ p : F4 × F4, v p * p.2 ^ 3 + (ω + 1) * ∑ p : F4 × F4, v p * p.1 ^ 3 = 0 := by
    have := m 0 0 (by decide); simp [mat419ext, mat419] at this
    rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e1 := pow_four p.1
    have e2 := pow_four p.2
    linear_combination (-(v p) * p.2 ^ 2) * e2 + (-(v p) * p.1 ^ 3) * hω +
      (-(v p) * ω ^ 2 * p.1 ^ 2) * e1 + (-ω * v p * p.1 ^ 3 * p.2 ^ 3) * h2
  have M30 : ∑ p : F4 × F4, v p * p.1 ^ 3 = 0 := by
    have : ∑ p : F4 × F4, v p * p.1 ^ 3 = (ω + 1 + ω) * ∑ p : F4 × F4, v p * p.1 ^ 3 := by
      rw [show ω + 1 + ω = 1 by linear_combination ω * h2]; ring
    linear_combination B - A
  have M03 : ∑ p : F4 × F4, v p * p.2 ^ 3 = 0 := by
    rw [M30, mul_zero, add_zero] at A; exact A
  have M13 : ∑ p : F4 × F4, v p * (p.1 * p.2 ^ 3) = 0 := by
    have := m 0 3 (by decide); simp [mat419ext, mat419] at this
    have e : ∑ p : F4 × F4, v p * (p.1 * p.2 ^ 3) + ω * ∑ p : F4 × F4, v p * p.1 = 0 := by
      rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have e1 := pow_four p.1
      linear_combination (-(v p) * ω) * e1
    rw [M10, mul_zero, add_zero] at e; exact e
  have M31 : ∑ p : F4 × F4, v p * (p.1 ^ 3 * p.2) = 0 := by
    have := m 0 4 (by decide); simp [mat419ext, mat419] at this
    have e : ∑ p : F4 × F4, v p * p.2 + ω * ∑ p : F4 × F4, v p * (p.1 ^ 3 * p.2) = 0 := by
      rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have e2 := pow_four p.2
      linear_combination (-(v p)) * e2
    rw [M01, zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left hω0
  -- v is affine
  set M23 := ∑ p : F4 × F4, v p * (p.1 ^ 2 * p.2 ^ 3)
  set M32 := ∑ p : F4 × F4, v p * (p.1 ^ 3 * p.2 ^ 2)
  set M33 := ∑ p : F4 × F4, v p * (p.1 ^ 3 * p.2 ^ 3)
  have haff : ∀ P : F4 × F4, v P = M33 + M23 * P.1 + M32 * P.2 := by
    intro P
    obtain ⟨s, t⟩ := P
    have hdel : v (s, t) = ∑ p : F4 × F4, v p * ((1 + (p.1 + s) ^ 3) * (1 + (p.2 + t) ^ 3)) := by
      simp only [indicator_poly, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Fintype.sum_eq_single (s, t)]
      · simp
      · intro p hp
        by_cases h1 : p.1 = s
        · have : p.2 ≠ t := fun h2 => hp (Prod.ext h1 h2)
          simp [h1, this]
        · simp [h1]
    have hexp : ∀ p : F4 × F4, v p * ((1 + (p.1 + s) ^ 3) * (1 + (p.2 + t) ^ 3)) =
        (1 + s ^ 3) * (1 + t ^ 3) * v p + (1 + s ^ 3) * t ^ 2 * (v p * p.2) +
        (1 + s ^ 3) * t * (v p * p.2 ^ 2) + (1 + s ^ 3) * (v p * p.2 ^ 3) +
        s ^ 2 * (1 + t ^ 3) * (v p * p.1) + s ^ 2 * t ^ 2 * (v p * (p.1 * p.2)) +
        s ^ 2 * t * (v p * (p.1 * p.2 ^ 2)) + s ^ 2 * (v p * (p.1 * p.2 ^ 3)) +
        s * (1 + t ^ 3) * (v p * p.1 ^ 2) + s * t ^ 2 * (v p * (p.1 ^ 2 * p.2)) +
        s * t * (v p * (p.1 ^ 2 * p.2 ^ 2)) + s * (v p * (p.1 ^ 2 * p.2 ^ 3)) +
        (1 + t ^ 3) * (v p * p.1 ^ 3) + t ^ 2 * (v p * (p.1 ^ 3 * p.2)) +
        t * (v p * (p.1 ^ 3 * p.2 ^ 2)) + v p * (p.1 ^ 3 * p.2 ^ 3) := by
      intro p
      set x := p.1; set y := p.2
      linear_combination (v p * ((1 + s ^ 3 + s ^ 2 * x + s * x ^ 2 + x ^ 3) * (t * y ^ 2 + t ^ 2 * y) +
        (1 + t ^ 3 + t ^ 2 * y + t * y ^ 2 + y ^ 3) * (s * x ^ 2 + s ^ 2 * x) +
        2 * (s * x ^ 2 + s ^ 2 * x) * (t * y ^ 2 + t ^ 2 * y))) * h2
    rw [hdel]
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [M00, M01, M02, M03, M10, M11, M12, M13, M20, M21, M22, M30, M31]
    ring
  have hcube := cube_affine ω hω M33 M23 M32
  have : ∑ p : F4 × F4, v p * v p * v p = ∑ p : F4 × F4, (M33 + M23 * p.1 + M32 * p.2) ^ 3 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [haff p]; ring
  rw [this, hcube] at hv3
  exact zero_ne_one hv3

end A19C419

open A19C419 in
theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat419 ω) 2 ∧ ThreeOrth (mat419 ω) 2 ∧ zDistance (mat419 ω) 2 = 3 ∧
      ∀ v : BinField 2 × BinField 2 → BinField 2, ¬ ThreeOrth (mat419ext ω v) 3 :=
  ⟨xgen ω hω, threeOrth ω hω, zdist ω hω, maximal ω hω⟩
