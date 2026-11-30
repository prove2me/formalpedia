-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:40:17.140916+00:00
-- url     : https://prove2.me/submissions/0f6d6c7e-9c02-4a42-81d6-02765e119a31

import Definitions.hex_ed.hex_02.Def_SpatialHalfspace_FullLabels_Construction
open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace
namespace D1Aux
open SpatialHalfspace.FullLabels
variable {D : ℕ}

lemma zpt_apply (e : Fin (D / 2)) (i : Bool) (k : Fin D) :
    (zpt e i) k = if k.val = 2 * e.val + i.toNat then 1 else 0 := by
  unfold zpt
  rw [PiLp.single_apply]
  congr 1
  simp [Fin.ext_iff]

lemma pp_apply (e : Fin (D / 2)) (j : Fin 3) (k : Fin D) :
    (pairPoint e j) k =
      (if j = 0 then (1/2 : ℝ) else if j = 1 then 1 else 0) * (if k.val = 2 * e.val then 1 else 0) +
      (if j = 0 then (1/2 : ℝ) else if j = 1 then 0 else 1) * (if k.val = 2 * e.val + 1 then 1 else 0) := by
  fin_cases j <;> simp [pairPoint, mid, midpoint2, zpt_apply]

lemma two_e_lt (e : Fin (D / 2)) : 2 * e.val + 1 < D := by have := e.isLt; omega

lemma pp_eq_iff (e e' : Fin (D / 2)) (j k : Fin 3) :
    pairPoint e' k = pairPoint e j ↔ e' = e ∧ k = j := by
  constructor
  · intro h
    have hc : ∀ c : Fin D, (pairPoint e' k) c = (pairPoint e j) c := fun c => by rw [h]
    have h1 := hc ⟨2 * e.val, by have := two_e_lt e; omega⟩
    have h2 := hc ⟨2 * e.val + 1, two_e_lt e⟩
    have h3 := hc ⟨2 * e'.val, by have := two_e_lt e'; omega⟩
    have h4 := hc ⟨2 * e'.val + 1, two_e_lt e'⟩
    simp only [pp_apply] at h1 h2 h3 h4
    by_cases hee : e' = e
    · subst hee
      refine ⟨rfl, ?_⟩
      fin_cases j <;> fin_cases k <;> simp at h1 h2 h3 h4 ⊢
    · exfalso
      have hv : e'.val ≠ e.val := fun hv => hee (Fin.ext hv)
      have a1 : ¬ (2 * e.val = 2 * e'.val) := by omega
      have a2 : ¬ (2 * e.val = 2 * e'.val + 1) := by omega
      have a3 : ¬ (2 * e.val + 1 = 2 * e'.val) := by omega
      have a4 : ¬ (2 * e.val + 1 = 2 * e'.val + 1) := by omega
      have a5 : ¬ (2 * e'.val = 2 * e.val) := by omega
      have a6 : ¬ (2 * e'.val = 2 * e.val + 1) := by omega
      have a7 : ¬ (2 * e'.val + 1 = 2 * e.val) := by omega
      have a8 : ¬ (2 * e'.val + 1 = 2 * e.val + 1) := by omega
      fin_cases j <;> fin_cases k <;> simp [a1, a2, a3] at h1 h2 h3 h4
  · rintro ⟨rfl, rfl⟩; rfl

lemma pp_ne_zero (e : Fin (D / 2)) (j : Fin 3) : pairPoint e j ≠ 0 := by
  intro h
  have h1 : (pairPoint e j) ⟨2 * e.val, by have := two_e_lt e; omega⟩ = (0 : Vec D) ⟨2 * e.val, by have := two_e_lt e; omega⟩ := by rw [h]
  have h2 : (pairPoint e j) ⟨2 * e.val + 1, two_e_lt e⟩ = (0 : Vec D) ⟨2 * e.val + 1, two_e_lt e⟩ := by rw [h]
  simp only [pp_apply] at h1 h2
  fin_cases j <;> simp at h1 h2


open Classical in
noncomputable def ind (A : Set (Example D)) (z : Example D) : ℝ := if z ∈ A then 1 else 0

lemma atom_real (m η : ℝ) (hm : 0 ≤ m) (h0 : 0 ≤ η) (h1 : η ≤ 1) (x : Vec D) (A : Set (Example D)) :
    (atom m x η A).toReal = m * η * ind A (x, true) + m * (1 - η) * ind A (x, false) := by
  classical
  unfold atom ind
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply, Measure.dirac_apply,
    ENNReal.toReal_add (by simp [Set.indicator]; split_ifs <;> simp) (by simp [Set.indicator]; split_ifs <;> simp)]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hm h0),
    ENNReal.toReal_ofReal (mul_nonneg hm (by linarith : (0:ℝ) ≤ 1 - η))]
  simp [Set.indicator]
  split_ifs <;> simp

lemma atom_ne_top (m η : ℝ) (x : Vec D) (A : Set (Example D)) : atom m x η A ≠ ⊤ := by
  unfold atom
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;>
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact measure_ne_top _ _

lemma zeta_pos : 0 < zeta := by unfold zeta rho alpha; norm_num
lemma alpha_pos : 0 < alpha := by unfold alpha; norm_num
lemma rho_pos : 0 < rho := by unfold rho alpha; norm_num


noncomputable def mass (k : Fin 3) : ℝ := ![alpha, rho, rho] k

lemma mass_pos (j : Fin 3) : 0 < mass j := by
  fin_cases j <;> simp [mass, alpha_pos, rho_pos]

lemma bitR_nonneg (b : Bool) : 0 ≤ bitR b := by unfold bitR; split_ifs <;> norm_num

lemma sum_coord (f : Fin D → ℝ) (n : ℕ) (hn : n < D) :
    ∑ k : Fin D, f k * (if k.val = n then 1 else 0) = f ⟨n, hn⟩ := by
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro k _ hk
    have : k.val ≠ n := fun h => hk (Fin.ext h)
    simp [this]
  · simp

noncomputable def ca (j : Fin 3) : ℝ := if j = 0 then 1 / 2 else if j = 1 then 1 else 0
noncomputable def cb (j : Fin 3) : ℝ := if j = 0 then 1 / 2 else if j = 1 then 0 else 1

lemma inner_pp (w : Vec D) (e : Fin (D / 2)) (j : Fin 3) :
    ⟪w, pairPoint e j⟫_ℝ = ca j * w ⟨2 * e.val, by have := two_e_lt e; omega⟩ + cb j * w ⟨2 * e.val + 1, two_e_lt e⟩ := by
  have h0 := two_e_lt e
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsplit : ∀ x : Fin D, (pairPoint e j).ofLp x * w.ofLp x =
      (w.ofLp x * ca j) * (if x.val = 2 * e.val then 1 else 0) +
      (w.ofLp x * cb j) * (if x.val = 2 * e.val + 1 then 1 else 0) := fun x => by
    rw [pp_apply]; simp only [ca, cb]; ring
  simp only [hsplit, Finset.sum_add_distrib]
  rw [sum_coord (fun x => w.ofLp x * ca j) (2 * e.val) (by omega),
    sum_coord (fun x => w.ofLp x * cb j) (2 * e.val + 1) h0]
  ring

lemma pattern_hs (w : Vec D) (e : Fin (D / 2)) :
    pattern (halfspace w 0) e =
      (decide (0 < (w ⟨2 * e.val, by have := two_e_lt e; omega⟩ + w ⟨2 * e.val + 1, two_e_lt e⟩) / 2),
       decide (0 < w ⟨2 * e.val, by have := two_e_lt e; omega⟩),
       decide (0 < w ⟨2 * e.val + 1, two_e_lt e⟩)) := by
  have e0 := inner_pp w e 0
  have e1 := inner_pp w e 1
  have e2 := inner_pp w e 2
  simp only [ca, cb, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (1:Fin 3) ≠ 0 by decide, if_false, if_true] at e0 e1 e2
  norm_num at e0 e1 e2
  simp only [pattern, halfspace, add_zero]
  have : mid e = pairPoint e 0 := rfl
  have h1 : zpt e false = pairPoint e 1 := rfl
  have h2 : zpt e true = pairPoint e 2 := rfl
  rw [this, h1, h2, e0, e1, e2]
  congr 2
  ring_nf

lemma pattern_feasible (w : Vec D) (e : Fin (D / 2)) : pattern (halfspace w 0) e ∈ feasiblePatterns := by
  rw [pattern_hs]
  generalize w ⟨2 * e.val, _⟩ = x
  generalize w ⟨2 * e.val + 1, _⟩ = y
  simp only [feasiblePatterns, Finset.mem_insert, Finset.mem_singleton]
  rcases lt_or_ge 0 x with hx | hx <;> rcases lt_or_ge 0 y with hy | hy
  · have : 0 < (x + y) / 2 := by linarith
    simp [hx, hy, this]
  · by_cases h : 0 < (x + y) / 2 <;> simp [hx, not_lt.2 hy, h]
  · by_cases h : 0 < (x + y) / 2 <;> simp [hy, not_lt.2 hx, h]
  · have : ¬ 0 < (x + y) / 2 := by linarith
    simp [not_lt.2 hx, not_lt.2 hy, this]

def coef : Bool × Bool × Bool → ℝ × ℝ
  | (false, false, false) => (-1, -1)
  | (true, true, false) => (2, -1)
  | (false, true, false) => (1, -1)
  | (true, false, true) => (-1, 2)
  | (false, false, true) => (-1, 1)
  | (true, true, true) => (1, 1)
  | _ => (0, 0)

noncomputable def wreal (pe : Fin (D / 2) → Bool × Bool × Bool) : Vec D :=
  WithLp.toLp 2 (fun k : Fin D => if h : k.val / 2 < D / 2 then
    (if k.val % 2 = 0 then (coef (pe ⟨k.val / 2, h⟩)).1 else (coef (pe ⟨k.val / 2, h⟩)).2) else 0)

lemma wreal_pattern (pe : Fin (D / 2) → Bool × Bool × Bool) (hpe : ∀ e, pe e ∈ feasiblePatterns)
    (e : Fin (D / 2)) : pattern (halfspace (wreal pe) 0) e = pe e := by
  rw [pattern_hs]
  have hx : (wreal pe) ⟨2 * e.val, by have := two_e_lt e; omega⟩ = (coef (pe e)).1 := by
    simp only [wreal, PiLp.toLp_apply]
    have : 2 * e.val / 2 = e.val := by omega
    rw [dif_pos (by simp only [this]; exact e.isLt)]
    simp only [this, show 2 * e.val % 2 = 0 by omega, if_true]
  have hy : (wreal pe) ⟨2 * e.val + 1, two_e_lt e⟩ = (coef (pe e)).2 := by
    simp only [wreal, PiLp.toLp_apply]
    have : (2 * e.val + 1) / 2 = e.val := by omega
    rw [dif_pos (by simp only [this]; exact e.isLt)]
    simp only [this, show (2 * e.val + 1) % 2 ≠ 0 by omega, if_false]
  rw [hx, hy]
  have := hpe e
  simp only [feasiblePatterns, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h | h | h <;> rw [h] <;> norm_num [coef]

lemma realize (pe : Fin (D / 2) → Bool × Bool × Bool) (hpe : ∀ e, pe e ∈ feasiblePatterns) :
    ∃ h ∈ homHalfspaces D, ∀ e, pattern h e = pe e :=
  ⟨halfspace (wreal pe) 0, ⟨_, rfl⟩, wreal_pattern pe hpe⟩

lemma feasible_of_hom (h : Vec D → Bool) (hh : h ∈ homHalfspaces D) (e : Fin (D / 2)) :
    pattern h e ∈ feasiblePatterns := by
  obtain ⟨w, rfl⟩ := hh; exact pattern_feasible w e


lemma hs_zero (w : Vec D) : halfspace w 0 (0 : Vec D) = false := by simp [halfspace]

lemma hom_zero (h : Vec D → Bool) (hh : h ∈ homHalfspaces D) : h 0 = false := by
  obtain ⟨w, rfl⟩ := hh; exact hs_zero w

lemma card_term : (Fintype.card (Term D) : ℝ) = ((D / 2 : ℕ) : ℝ) * 2 := by
  simp [Fintype.card_prod]

noncomputable def supp (u : Term D) : Finset (Vec D) := {0, mid u.1, zpt u.1 false, zpt u.1 true}

lemma dist_facts (e : Fin (D / 2)) :
    (0 : Vec D) ≠ mid e ∧ (0 : Vec D) ≠ zpt e false ∧ (0 : Vec D) ≠ zpt e true ∧
    mid e ≠ zpt e false ∧ mid e ≠ zpt e true ∧ zpt e false ≠ zpt e true := by
  refine ⟨fun h => pp_ne_zero e 0 h.symm, fun h => pp_ne_zero e 1 h.symm, fun h => pp_ne_zero e 2 h.symm,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := ((pp_eq_iff e e 1 0).1 h).2; exact absurd this (by decide)
  · have := ((pp_eq_iff e e 2 0).1 h).2; exact absurd this (by decide)
  · have := ((pp_eq_iff e e 2 1).1 h).2; exact absurd this (by decide)

lemma muD_null (u : Term D) : muD D u ((↑(supp u) : Set (Vec D))ᶜ) = 0 := by
  unfold muD
  simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, supp, Set.indicator]

section
variable (P : Term D → Measure (Example D)) (hP : P ∈ env (muD D))
include hP

lemma Pu_prob (u : Term D) : IsProbabilityMeasure (P u) := (hP u).1

lemma Pu_fst (u : Term D) (S : Set (Vec D)) (hS : MeasurableSet S) :
    P u (S ×ˢ Set.univ) = muD D u S := by
  rw [← (hP u).2, Measure.map_apply measurable_fst hS, Set.prod_univ]

lemma Pu_null (u : Term D) : P u (((↑(supp u) : Set (Vec D))ᶜ) ×ˢ Set.univ) = 0 := by
  rw [Pu_fst P hP u _ (Finset.measurableSet _).compl, muD_null]

lemma Pu_eq (u : Term D) (A : Set (Example D)) :
    P u A = P u (A ∩ ((↑(supp u) : Set (Vec D)) ×ˢ Set.univ)) := by
  apply le_antisymm
  · calc P u A ≤ P u ((A ∩ ((↑(supp u) : Set (Vec D)) ×ˢ Set.univ)) ∪
          (((↑(supp u) : Set (Vec D))ᶜ) ×ˢ Set.univ)) := by
          apply measure_mono
          intro z hz
          by_cases h : z.1 ∈ (↑(supp u) : Set (Vec D))
          · exact Or.inl ⟨hz, h, trivial⟩
          · exact Or.inr ⟨h, trivial⟩
      _ ≤ _ := by
          refine le_trans (measure_union_le _ _) ?_
          rw [Pu_null P hP u, add_zero]
  · exact measure_mono Set.inter_subset_left

lemma Pu_real (u : Term D) (A : Set (Example D)) :
    (P u A).toReal = ∑ x ∈ supp u, ∑ c : Bool, (P u {(x, c)}).toReal * ind A (x, c) := by
  haveI := Pu_prob P hP u
  classical
  have hset : A ∩ ((↑(supp u) : Set (Vec D)) ×ˢ Set.univ) =
      ↑((supp u ×ˢ (Finset.univ : Finset Bool)).filter (fun z => z ∈ A)) := by
    ext z; simp [and_comm]
  rw [Pu_eq P hP u, hset, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
  simp [ind]

lemma Pu_mass (u : Term D) (j : Fin 3) :
    (P u ({pairPoint u.1 j} ×ˢ Set.univ)).toReal = mass j := by
  rw [Pu_fst P hP u _ (measurableSet_singleton _)]
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dist_facts (D := D) u.1
  have : muD D u {pairPoint u.1 j} = ENNReal.ofReal (mass j) := by
    unfold muD
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
    have e4 := d4.symm; have e5 := d5.symm; have e6 := d6.symm
    fin_cases j <;> simp [pairPoint, mass, d1, d2, d3, d4, d5, d6, e4, e5, e6]
  rw [this, ENNReal.toReal_ofReal (mass_pos j).le]

lemma Pu_zero_mass (u : Term D) : (P u ({(0 : Vec D)} ×ˢ Set.univ)).toReal = zeta := by
  rw [Pu_fst P hP u _ (measurableSet_singleton _)]
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dist_facts (D := D) u.1
  have : muD D u {(0 : Vec D)} = ENNReal.ofReal zeta := by
    unfold muD
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
    simp [d1.symm, d2.symm, d3.symm]
  rw [this, ENNReal.toReal_ofReal zeta_pos.le]

lemma Pu_split (u : Term D) (x : Vec D) :
    (P u {(x, true)}).toReal + (P u {(x, false)}).toReal = (P u ({x} ×ˢ Set.univ)).toReal := by
  haveI := Pu_prob P hP u
  have : ({x} ×ˢ Set.univ : Set (Example D)) = {(x, true)} ∪ {(x, false)} := by
    ext ⟨y, c⟩; cases c <;> simp
  rw [this, measure_union (by simp) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma Pu_true (u : Term D) (j : Fin 3) :
    (P u {(pairPoint u.1 j, true)}).toReal = mass j * condProbOne (P u) (pairPoint u.1 j) := by
  unfold condProbOne
  rw [Pu_mass P hP u j]
  have := mass_pos j
  field_simp

lemma Pu_false (u : Term D) (j : Fin 3) :
    (P u {(pairPoint u.1 j, false)}).toReal = mass j - mass j * condProbOne (P u) (pairPoint u.1 j) := by
  have := Pu_split P hP u (pairPoint u.1 j)
  rw [Pu_mass P hP u j, Pu_true P hP u j] at this
  linarith

lemma Pu_risk (u : Term D) (h : Vec D → Bool) (h0 : h 0 = false) :
    (P u {z | h z.1 ≠ z.2}).toReal = (P u {((0 : Vec D), true)}).toReal +
      ∑ j : Fin 3, mass j * bernLoss (h (pairPoint u.1 j)) (condProbOne (P u) (pairPoint u.1 j)) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dist_facts (D := D) u.1
  rw [Pu_real P hP u]
  unfold supp
  rw [Finset.sum_insert (by simp [d1, d2, d3]), Finset.sum_insert (by simp [d4, d5]),
    Finset.sum_insert (by simp [d6]), Finset.sum_singleton]
  have e0 : mid u.1 = pairPoint u.1 0 := rfl
  have e1 : zpt u.1 false = pairPoint u.1 1 := rfl
  have e2 : zpt u.1 true = pairPoint u.1 2 := rfl
  simp only [Fintype.sum_bool, Fin.sum_univ_three, e0, e1, e2, Pu_true P hP u, Pu_false P hP u]
  simp only [ind, Set.mem_setOf_eq, h0]
  simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, if_true, not_true_eq_false, if_false,
    mul_one, mul_zero, add_zero]
  generalize condProbOne (P u) (pairPoint u.1 0) = c0
  generalize condProbOne (P u) (pairPoint u.1 1) = c1
  generalize condProbOne (P u) (pairPoint u.1 2) = c2
  rcases Bool.eq_false_or_eq_true (h (pairPoint u.1 0)) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (h (pairPoint u.1 1)) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (h (pairPoint u.1 2)) with h3 | h3 <;>
  simp only [h1, h2, h3, bernLoss, bitR] <;> norm_num <;> ring


lemma mixP_real (A : Set (Example D)) :
    (mixture P A).toReal = (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * ∑ u, (P u A).toReal := by
  have hfin : ∀ u, P u A ≠ ⊤ := fun u => by haveI := Pu_prob P hP u; exact measure_ne_top _ _
  unfold mixture
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun u _ => hfin u), ENNReal.toReal_inv, ENNReal.toReal_natCast, card_term]

lemma origin_eq (hD : 2 ≤ D) :
    originRisk P = (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * ∑ u, (P u {((0 : Vec D), true)}).toReal := by
  have hq : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by
    have : 0 < D / 2 := by omega
    exact_mod_cast this
  unfold originRisk condProbOne
  rw [mixP_real P hP, mixP_real P hP]
  simp only [Pu_zero_mass P hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_term]
  have := zeta_pos
  field_simp

lemma risk_formula (hD : 2 ≤ D) (h : Vec D → Bool) (h0 : h 0 = false) :
    SpatialHalfspace.FullLabels.risk (mixture P) h =
      originRisk P + (((D / 2 : ℕ) : ℝ))⁻¹ * ∑ e : Fin (D / 2), pairRisk (pairEta P e) (pattern h e) := by
  have hq : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by
    have : 0 < D / 2 := by omega
    exact_mod_cast this
  unfold SpatialHalfspace.FullLabels.risk
  rw [mixP_real P hP, origin_eq P hP hD]
  simp only [Pu_risk P hP _ h h0, Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [Fin.sum_univ_three, pairRisk, pairEta, pattern, mass, bernLoss]
  have e0 : mid e = pairPoint e 0 := rfl
  have e1 : zpt e false = pairPoint e 1 := rfl
  have e2 : zpt e true = pairPoint e 2 := rfl
  simp only [e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

end

open SpatialHalfspace.FullLabels in
theorem b1_main (D : ℕ) (hD : 2 ≤ D) (P : Term D → Measure (Example D)) (hP : P ∈ env (muD D)) :
    (∀ h ∈ homHalfspaces D, SpatialHalfspace.FullLabels.risk (mixture P) h =
        originRisk P + (((D / 2 : ℕ) : ℝ))⁻¹ * ∑ e : Fin (D / 2), pairRisk (pairEta P e) (pattern h e)) ∧
    optRisk (mixture P) =
      originRisk P + (((D / 2 : ℕ) : ℝ))⁻¹ * ∑ e : Fin (D / 2), minPairRisk (pairEta P e) := by
  have hR := fun h hh => risk_formula P hP hD h (hom_zero h hh)
  refine ⟨hR, ?_⟩
  have hq : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by
    have : 0 < D / 2 := by omega
    exact_mod_cast this
  have hne : feasiblePatterns.Nonempty := ⟨(false, false, false), by decide⟩
  choose bmin hbmem hbeq using fun e => Finset.exists_mem_eq_inf' hne (pairRisk (pairEta P e))
  obtain ⟨h, ⟨w0, rfl⟩, hpat⟩ := realize bmin hbmem
  have hbdd : BddBelow (Set.range fun w : Vec D =>
      SpatialHalfspace.FullLabels.risk (mixture P) (halfspace w 0)) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact ENNReal.toReal_nonneg⟩
  unfold optRisk
  apply le_antisymm
  · refine le_trans (ciInf_le hbdd w0) (le_of_eq ?_)
    rw [hR _ ⟨w0, rfl⟩]
    congr 2
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hpat, minPairRisk, hbeq]
  · refine le_ciInf fun w => ?_
    rw [hR _ ⟨w, rfl⟩]
    gcongr with e
    exact Finset.inf'_le _ (feasible_of_hom _ ⟨w, rfl⟩ e)

lemma bl_lip (b : Bool) (t t' : ℝ) : |bernLoss b t - bernLoss b t'| = |t - t'| := by
  cases b <;> simp [bernLoss, bitR]
  rw [show t + (1 - 2 * t) - (t' + (1 - 2 * t')) = -(t - t') by ring, abs_neg]

lemma pair_lip (η η' : Fin 3 → ℝ) (τ : ℝ) (h : ∀ j, |η j - η' j| ≤ τ) (b : Bool × Bool × Bool) :
    |pairRisk η b - pairRisk η' b| ≤ (alpha + 2 * rho) * τ := by
  have h0 := bl_lip b.1 (η 0) (η' 0)
  have h1 := bl_lip b.2.1 (η 1) (η' 1)
  have h2 := bl_lip b.2.2 (η 2) (η' 2)
  have := alpha_pos; have := rho_pos
  have e : pairRisk η b - pairRisk η' b = alpha * (bernLoss b.1 (η 0) - bernLoss b.1 (η' 0)) +
      rho * (bernLoss b.2.1 (η 1) - bernLoss b.2.1 (η' 1)) +
      rho * (bernLoss b.2.2 (η 2) - bernLoss b.2.2 (η' 2)) := by unfold pairRisk; ring
  rw [e]
  calc _ ≤ |alpha * (bernLoss b.1 (η 0) - bernLoss b.1 (η' 0))| +
        |rho * (bernLoss b.2.1 (η 1) - bernLoss b.2.1 (η' 1))| +
        |rho * (bernLoss b.2.2 (η 2) - bernLoss b.2.2 (η' 2))| := abs_add_three _ _ _
    _ = alpha * |η 0 - η' 0| + rho * |η 1 - η' 1| + rho * |η 2 - η' 2| := by
        rw [abs_mul, abs_mul, abs_mul, h0, h1, h2, abs_of_pos alpha_pos, abs_of_pos rho_pos]
    _ ≤ alpha * τ + rho * τ + rho * τ := by gcongr <;> exact h _
    _ = (alpha + 2 * rho) * τ := by ring

end D1Aux

open SpatialHalfspace.FullLabels D1Aux in
theorem solution (D : ℕ) (hD : 2 ≤ D) (P : Term D → Measure (Example D)) (hP : P ∈ env (muD D))
    (τ : ℝ) (hτ : 0 < τ) (ηt : Fin (D / 2) → Fin 3 → ℝ) (hηt : ∀ e j, 0 ≤ ηt e j ∧ ηt e j ≤ 1)
    (hclose : ∀ e j, |ηt e j - pairEta P e j| ≤ τ) (bhat : Fin (D / 2) → Bool × Bool × Bool)
    (hbhat : ∀ e, bhat e ∈ feasiblePatterns ∧
      ∀ b ∈ feasiblePatterns, pairRisk (ηt e) (bhat e) ≤ pairRisk (ηt e) b) :
    (∃ h ∈ homHalfspaces D, ∀ e, pattern h e = bhat e) ∧
    ∀ h ∈ homHalfspaces D, (∀ e, pattern h e = bhat e) →
      SpatialHalfspace.FullLabels.risk (mixture P) h - optRisk (mixture P) ≤
        2 * (alpha + 2 * rho) * τ := by
  refine ⟨realize bhat (fun e => (hbhat e).1), fun h hh hpat => ?_⟩
  obtain ⟨hR, hopt⟩ := b1_main D hD P hP
  have hq : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by
    have : 0 < D / 2 := by omega
    exact_mod_cast this
  have hne : feasiblePatterns.Nonempty := ⟨(false, false, false), by decide⟩
  rw [hR h hh, hopt]
  have hterm : ∀ e, pairRisk (pairEta P e) (pattern h e) - minPairRisk (pairEta P e) ≤
      2 * (alpha + 2 * rho) * τ := fun e => by
    obtain ⟨bs, hbs, hbeq⟩ := Finset.exists_mem_eq_inf' hne (pairRisk (pairEta P e))
    have hm : minPairRisk (pairEta P e) = pairRisk (pairEta P e) bs := hbeq
    rw [hm, hpat]
    have l1 := pair_lip (ηt e) (pairEta P e) τ (hclose e) (bhat e)
    have l2 := pair_lip (ηt e) (pairEta P e) τ (hclose e) bs
    have m := (hbhat e).2 bs hbs
    rw [abs_le] at l1 l2
    linarith [l1.1, l2.2]
  have : originRisk P + (((D / 2 : ℕ) : ℝ))⁻¹ * ∑ e : Fin (D / 2), pairRisk (pairEta P e) (pattern h e) -
      (originRisk P + (((D / 2 : ℕ) : ℝ))⁻¹ * ∑ e : Fin (D / 2), minPairRisk (pairEta P e)) =
      (((D / 2 : ℕ) : ℝ))⁻¹ * ∑ e : Fin (D / 2),
        (pairRisk (pairEta P e) (pattern h e) - minPairRisk (pairEta P e)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [this]
  calc _ ≤ (((D / 2 : ℕ) : ℝ))⁻¹ * ∑ _e : Fin (D / 2), 2 * (alpha + 2 * rho) * τ := by
        gcongr with e; exact hterm e
    _ = 2 * (alpha + 2 * rho) * τ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
