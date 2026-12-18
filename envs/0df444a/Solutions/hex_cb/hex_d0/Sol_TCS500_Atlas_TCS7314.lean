-- Prove2me | solution 1 for TCS500.Atlas.TCS7314
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T11:50:08.910818+00:00
-- url     : https://prove2.me/submissions/8aef9027-f52e-4b8f-9c15-d06a95dd7622

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

/- Discrete version of the splitting argument of Karingula and Lovett,
   "An elementary proof of the Komlós conjecture", arXiv:2609.20979.
   We use affine inequalities instead of explicitly transporting convex
   combinations, and estimate the overlap directly on an integer lattice. -/

noncomputable section
open Function

variable {G : Type} {m n : ℕ}

private def moment (P f : G → ℝ) := ∑ᶠ z, P z * f z

private lemma moment_sub_const {P : G → ℝ} (hP : HasFiniteSupport P) (f : G → ℝ) (c : ℝ) :
    moment P (fun z => f z - c) = moment P f - (∑ᶠ z, P z) * c := by
  unfold moment
  simp only [mul_sub]
  rw [finsum_sub_distrib (hP.fun_mul_left f) (hP.fun_mul_left (fun _ => c)), finsum_mul P c]

private lemma sum_bits (F : G × Fin 2 → ℝ) (hF : HasFiniteSupport F) :
    (∑ᶠ p, F p) = ∑ᶠ z, (F (z, 0) + F (z, 1)) := by
  classical
  let s := (hF.image Prod.fst).toFinset
  have hs : ∀ p, F p ≠ 0 → p.1 ∈ s :=
    fun p hp => (hF.image Prod.fst).mem_toFinset.mpr ⟨p, hp, rfl⟩
  rw [finsum_eq_sum_of_support_subset F (s := s ×ˢ Finset.univ)
    (fun p hp => Finset.mem_product.mpr ⟨hs p hp, Finset.mem_univ _⟩), Finset.sum_product]
  simp_rw [Fin.sum_univ_two]
  symm
  apply finsum_eq_sum_of_support_subset
  intro z hz
  by_contra h
  have h0 : F (z, 0) = 0 := by_contra fun h' => h (hs (z, 0) h')
  have h1 : F (z, 1) = 0 := by_contra fun h' => h (hs (z, 1) h')
  exact hz (by simp [h0, h1])

section Splitting
variable [AddCommGroup G] {P : G → ℝ}

private def overlap (P : G → ℝ) (u z : G) := min (P (z + u)) (P (z - u))

-- No normalization: splitting doubles the mass. The second layer records
-- exactly the common mass of the two translates.
private def layers (P : G → ℝ) (v : G) (p : G × Fin 2) :=
  if p.2 = 0 then max (P (p.1 + v)) (P (p.1 - v)) else overlap P v p.1

private lemma overlap_finite (hP : HasFiniteSupport P) (v : G) :
    HasFiniteSupport (overlap P v) :=
  (hP.fun_comp_of_injective (add_left_injective v)).min
    (hP.fun_comp_of_injective (sub_left_injective (b := v)))

private lemma layers_finite (hP : HasFiniteSupport P) (v : G) :
    HasFiniteSupport (layers P v) := by
  have hp := hP.fun_comp_of_injective (add_left_injective v)
  have hm := hP.fun_comp_of_injective (sub_left_injective (b := v))
  refine Set.Finite.subset (((hp.max hm).union (hp.min hm)).prod
    (Set.finite_univ (α := Fin 2))) ?_
  rintro ⟨z, b⟩ h
  refine ⟨?_, Set.mem_univ _⟩
  change layers P v (z, b) ≠ 0 at h
  by_cases hb : b = 0
  · exact Or.inl (by simpa [layers, hb] using h)
  · exact Or.inr (by simpa [layers, hb, overlap] using h)

private lemma layers_nonneg (hp : ∀ z, 0 ≤ P z) (v : G) (p : G × Fin 2) :
    0 ≤ layers P v p := by
  unfold layers overlap
  split
  · exact le_max_of_le_left (hp _)
  · exact le_min (hp _) (hp _)

-- An affine test on the first coordinate, with a bonus l on the common layer.
private lemma moment_layers (hP : HasFiniteSupport P) (v : G) (f : G → ℝ) (a k l : ℝ)
    (ha : ∀ z, f (z + v) = f z + a) :
    moment (layers P v) (fun p => f p.1 - k + if p.2 = 0 then 0 else l) =
      2 * (moment P f - (∑ᶠ z, P z) * k) + (∑ᶠ z, overlap P v z) * l := by
  have hs (z : G) : f (z - v) = f z - a := by
    have h := ha (z - v)
    rw [sub_add_cancel] at h
    linarith
  have hp := hP.fun_comp_of_injective (add_left_injective v)
  have hm := hP.fun_comp_of_injective (sub_left_injective (b := v))
  let F := fun z => P z * (f z - (k + a))
  let H := fun z => P z * (f z - (k - a))
  calc
    _ = ∑ᶠ z, ((F (z + v) + H (z - v)) + overlap P v z * l) := by
      unfold moment
      rw [sum_bits _ ((layers_finite hP v).fun_mul_left _)]
      apply finsum_congr
      intro z
      simp only [layers, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false, overlap,
        add_zero, F, H, ha, hs]
      rw [mul_add (min _ _) (f z - k), ← add_assoc, ← add_mul, max_add_min]
      ring
    _ = moment P (fun z => f z - (k + a)) + moment P (fun z => f z - (k - a)) +
        (∑ᶠ z, overlap P v z) * l := by
      have hF : HasFiniteSupport (fun z => F (z + v)) := hp.fun_mul_left _
      have hH : HasFiniteSupport (fun z => H (z - v)) := hm.fun_mul_left _
      rw [finsum_add_distrib (hF.fun_add hH) ((overlap_finite hP v).fun_mul_left _),
        finsum_add_distrib hF hH, ← finsum_mul]
      exact congrArg (· + (∑ᶠ z, overlap P v z) * l) (congrArg₂ (· + ·)
        (finsum_comp_equiv (Equiv.addRight v) (f := F))
        (finsum_comp_equiv (Equiv.subRight v) (f := H)))
    _ = _ := by rw [moment_sub_const hP, moment_sub_const hP]; ring

private lemma mass_layers (hP : HasFiniteSupport P) (v : G) :
    (∑ᶠ p, layers P v p) = 2 * ∑ᶠ z, P z := by
  simpa [moment] using moment_layers hP v (fun _ => 1) 0 0 0 (fun _ => by simp)

-- Sorting is monotone and commutes with all remaining translations.
private lemma overlap_layers (hP : HasFiniteSupport P) (v u : G) :
    2 * (∑ᶠ z, overlap P u z) ≤ ∑ᶠ p, overlap (layers P v) (u, 0) p := by
  have ho := overlap_finite hP u
  rw [← mass_layers ho v]
  refine finsum_le_finsum' (layers_finite ho v)
    (overlap_finite (layers_finite hP v) (u, 0)) ?_
  rintro ⟨z, b⟩
  simp only [layers, overlap, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    add_zero, sub_zero, add_right_comm z u v, add_sub_right_comm z u v,
    sub_add_eq_add_sub z u v, sub_right_comm z u v]
  split
  · exact le_min (max_le_max (min_le_left _ _) (min_le_left _ _))
      (max_le_max (min_le_right _ _) (min_le_right _ _))
  · exact le_min (min_le_min (min_le_left _ _) (min_le_left _ _))
      (min_le_min (min_le_right _ _) (min_le_right _ _))

-- Three times the unnormalized value of f at the shifted barycentre.
private def score (P : G → ℝ) (x : Fin n → ℝ) (f : G → ℝ) (d : Fin n → ℝ) :=
  3 * moment P f + (∑ᶠ z, P z) * ∑ j, d j * x j

private def balanced (P : G → ℝ) (w : Fin n → G) (x : Fin n → ℝ) :=
  ∀ (f : G → ℝ) (d : Fin n → ℝ), (∀ z j, f (z + w j) = f z + d j) →
    (∀ z, 0 < P z → f z ≤ 0) → score P x f d ≤ 0

omit [AddCommGroup G] in
private lemma score_linear (hP : HasFiniteSupport P) (x : Fin n → ℝ)
    (f g : G → ℝ) (d e : Fin n → ℝ) (r s : ℝ) :
    score P x (fun z => r * f z + s * g z) (fun j => r * d j + s * e j) =
      r * score P x f d + s * score P x g e := by
  have h : moment P (fun z => r * f z + s * g z) = r * moment P f + s * moment P g := by
    unfold moment
    simp only [mul_add, mul_left_comm (P _) r, mul_left_comm (P _) s]
    rw [finsum_add_distrib (HasFiniteSupport.fun_mul_right _ (hP.fun_mul_left f))
      (HasFiniteSupport.fun_mul_right _ (hP.fun_mul_left g)), ← mul_finsum, ← mul_finsum]
  unfold score
  rw [h]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable {v : G} {w : Fin n → G} {x : Fin n → ℝ}

-- If one parent gives the bound k and having both improves it by l,
-- the common layer pays at least l in the score.
private lemma pull_bound (hP : HasFiniteSupport P)
    (hv : 2 * (∑ᶠ z, P z) ≤ 3 * ∑ᶠ z, overlap P v z)
    (hx : balanced (layers P v) (fun j => (w j, 0)) x)
    (f : G → ℝ) (d : Fin n → ℝ) (a k l : ℝ) (hl : 0 ≤ l)
    (hd : ∀ z j, f (z + w j) = f z + d j) (ha : ∀ z, f (z + v) = f z + a)
    (h0 : ∀ z, 0 < P (z + v) ∨ 0 < P (z - v) → f z ≤ k)
    (h1 : ∀ z, 0 < P (z + v) → 0 < P (z - v) → f z ≤ k - l) :
    score P x f d ≤ (∑ᶠ z, P z) * (3 * k - l) := by
  have h := hx (fun p => f p.1 - k + if p.2 = 0 then 0 else l) d (by
    rintro ⟨z, b⟩ j
    simp only [Prod.fst_add, Prod.snd_add, add_zero, hd]
    ring) (by
    rintro ⟨z, b⟩ h
    simp only [layers, overlap] at h
    by_cases hb : b = 0
    · rw [if_pos hb, lt_max_iff] at h
      simp only [hb, if_true, add_zero]
      exact sub_nonpos.mpr (h0 z h)
    · rw [if_neg hb, lt_min_iff] at h
      simp only [hb, if_false]
      linarith only [h1 z h.1 h.2])
  unfold score at h ⊢
  rw [moment_layers hP v f a k l ha, mass_layers hP] at h
  linarith only [h, mul_le_mul_of_nonneg_right hv hl]

-- If each sign violated a supporting inequality, the two slopes would
-- have opposite signs. Cancel them: both parents then give the same value,
-- but the common layer improves it enough to contradict both violations.
private lemma choose_sign (hP : HasFiniteSupport P)
    (hv : 2 * (∑ᶠ z, P z) ≤ 3 * ∑ᶠ z, overlap P v z)
    (hx : balanced (layers P v) (fun j => (w j, 0)) x) :
    ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      ∀ (f : G → ℝ) (d : Fin n → ℝ) (a : ℝ), (∀ z j, f (z + w j) = f z + d j) →
        (∀ z, f (z + v) = f z + a) → (∀ z, 0 < P z → f z ≤ 0) →
        score P x f d + (∑ᶠ z, P z) * (a * t) ≤ 0 := by
  have single (f : G → ℝ) (d : Fin n → ℝ) (a : ℝ)
      (hd : ∀ z j, f (z + w j) = f z + d j) (ha : ∀ z, f (z + v) = f z + a)
      (hf : ∀ z, 0 < P z → f z ≤ 0) :
      score P x f d ≤ (∑ᶠ z, P z) * |a| := by
    have hplus (z : G) (h : 0 < P (z + v)) : f z ≤ -a := by
      have := hf _ h
      rw [ha] at this
      linarith
    have hminus (z : G) (h : 0 < P (z - v)) : f z ≤ a := by
      have := ha (z - v)
      rw [sub_add_cancel] at this
      linarith only [this, hf _ h]
    have h := pull_bound hP hv hx f d a |a| (2 * |a|) (by positivity) hd ha
      (fun z hz => hz.elim (fun hp => (hplus z hp).trans (neg_le_abs _))
        (fun hm => (hminus z hm).trans (le_abs_self _)))
      (fun z hp hm => by
        rcases le_total 0 a with h | h
        · rw [abs_of_nonneg h]; linarith only [hplus z hp]
        · rw [abs_of_nonpos h]; linarith only [hminus z hm])
    linarith only [h]
  by_contra! h
  obtain ⟨f, d, a, hd, ha, hf, hF⟩ := h 1 (Or.inl rfl)
  obtain ⟨g, e, b, he, hb, hg, hG⟩ := h (-1) (Or.inr rfl)
  have ap : 0 < a := by
    by_contra! h'
    have := single f d a hd ha hf
    rw [abs_of_nonpos h'] at this
    linarith only [this, hF]
  have bp : 0 < -b := by
    by_contra! h'
    have := single g e b he hb hg
    rw [abs_of_nonneg (by linarith : 0 ≤ b)] at this
    linarith only [this, hG]
  let F := fun z => -b * f z + a * g z
  have hshift (z : G) : F (z + v) = F z + 0 := by
    unfold F
    rw [ha, hb]
    ring
  have hzero (z : G) (hz : 0 < P z) : F z ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos bp.le (hf z hz))
      (mul_nonpos_of_nonneg_of_nonpos ap.le (hg z hz))
  have hc := pull_bound hP hv hx F (fun j => -b * d j + a * e j) 0 0 (2 * (-b) * a)
    (mul_nonneg (mul_nonneg (by norm_num) bp.le) ap.le)
    (fun z j => by unfold F; rw [hd, he]; ring) hshift
    (fun z hz => by
      rcases hz with hp | hm
      · simpa only [hshift, add_zero] using hzero _ hp
      · have := hshift (z - v)
        rw [sub_add_cancel] at this
        linarith only [this, hzero _ hm])
    (fun z hp hm => by
      have h₁ := hf _ hp
      rw [ha] at h₁
      have h₂ := hb (z - v)
      rw [sub_add_cancel] at h₂
      have h₃ : g z - b ≤ 0 := by linarith only [h₂, hg _ hm]
      unfold F
      linarith only [mul_nonpos_of_nonneg_of_nonpos bp.le h₁,
        mul_nonpos_of_nonneg_of_nonpos ap.le h₃])
  unfold F at hc
  rw [score_linear hP] at hc
  linarith only [hc, mul_pos bp hF, mul_pos ap hG]

private theorem sign_of_overlap (n : ℕ) (P : G → ℝ) (hP : HasFiniteSupport P)
    (hp : ∀ z, 0 ≤ P z) (V : Fin n → G)
    (hV : ∀ j, 2 * (∑ᶠ z, P z) ≤ 3 * ∑ᶠ z, overlap P (V j) z) :
    ∃ x : Fin n → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ balanced P V x := by
  induction n generalizing G with
  | zero =>
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    intro f d _ hf
    have h : moment P f ≤ 0 := by
      refine finsum_induction (fun t : ℝ => t ≤ 0) le_rfl
        (fun _ _ => add_nonpos) (fun z => ?_)
      rcases (hp z).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (hf z h)
    simp only [score, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    linarith
  | succ n ih =>
    let v := V 0
    let w := fun j : Fin n => V j.succ
    obtain ⟨x, hx, hb⟩ := ih (layers P v) (layers_finite hP v) (layers_nonneg hp v)
      (fun j => (w j, 0)) (fun j => by
        rw [mass_layers hP]
        linarith only [hV j.succ, overlap_layers hP v (w j)])
    obtain ⟨t, ht, h⟩ := choose_sign hP (hV 0) hb
    refine ⟨Fin.cons t x, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using ht
      | succ j => simpa only [Fin.cons_succ] using hx j
    · intro f d hd hf
      have ht' := h f (fun j => d j.succ) (d 0) (fun z j => hd z j.succ)
        (fun z => hd z 0) hf
      unfold score at ht' ⊢
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith only [ht']

end Splitting

-- A discrete Hellinger estimate. For either choice of the minimum the
-- pointwise inequality reduces to the nonnegativity of a square.
private lemma overlap_of_corr [AddCommGroup G] (F : G → ℝ) (hF : HasFiniteSupport F) (u : G)
    (hc : 17 * (∑ᶠ z, F z ^ 2) ≤ 18 * ∑ᶠ z, F (z + u) * F (z - u)) :
    2 * (∑ᶠ z, F z ^ 2) ≤ 3 * ∑ᶠ z, overlap (fun y => F y ^ 2) u z := by
  let P := fun z => F z ^ 2
  have hp : HasFiniteSupport P := hF.fun_comp (g := fun t => t ^ 2) (by norm_num)
  have ha := hp.fun_comp_of_injective (add_left_injective u)
  have hb := hp.fun_comp_of_injective (sub_left_injective (b := u))
  have ht := (hF.fun_comp_of_injective (add_left_injective u)).fun_mul_left (fun z => F (z - u))
  have ho := overlap_finite hp u
  have h : (∑ᶠ z, 24 * (F (z + u) * F (z - u))) ≤
      ∑ᶠ z, (7 * overlap P u z + 9 * (P (z + u) + P (z - u))) := by
    refine finsum_le_finsum' (ht.fun_mul_right _) ((ho.fun_mul_right _).fun_add
      ((ha.fun_add hb).fun_mul_right _)) ?_
    intro z
    simp only [overlap, P]
    rcases le_total (F (z + u) ^ 2) (F (z - u) ^ 2) with h | h
    · rw [min_eq_left h]
      linarith only [sq_nonneg (4 * F (z + u) - 3 * F (z - u))]
    · rw [min_eq_right h]
      linarith only [sq_nonneg (3 * F (z + u) - 4 * F (z - u))]
  rw [finsum_add_distrib (ho.fun_mul_right _) ((ha.fun_add hb).fun_mul_right _),
    ← mul_finsum, ← mul_finsum, ← mul_finsum, finsum_add_distrib ha hb] at h
  have h₁ : (∑ᶠ z, P (z + u)) = ∑ᶠ z, P z := finsum_comp_equiv (Equiv.addRight u) (f := P)
  have h₂ : (∑ᶠ z, P (z - u)) = ∑ᶠ z, P z := finsum_comp_equiv (Equiv.subRight u) (f := P)
  rw [h₁, h₂] at h
  unfold P at h
  linarith only [hc, h]

-- The one-dimensional tent has radius 18n. All translates needed below
-- fit inside [-19n,19n], so all the correlation computations are finite.
private def interval (k n : ℕ) := Finset.Icc (-(k * n : ℤ)) (k * n : ℤ)

private lemma mem_interval {k : ℕ} {z : ℤ} :
    z ∈ interval k n ↔ |(z : ℝ)| ≤ (k : ℝ) * n := by
  rw [interval, Finset.mem_Icc, ← abs_le, ← Int.cast_le (R := ℝ),
    Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]

private lemma interval_card (k n : ℕ) :
    ((interval k n).card : ℝ) = 2 * (k : ℝ) * n + 1 := by
  rw [interval, Int.card_Icc, sub_neg_eq_add]
  have h : ((k : ℤ) * n + 1 + (k : ℤ) * n).toNat = 2 * k * n + 1 := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by positivity)]
    push_cast
    ring
  rw [h]
  push_cast
  ring

private def tent (n : ℕ) (z : ℤ) : ℝ := max (18 * (n : ℝ) - |(z : ℝ)|) 0

private lemma tent_bound {z : ℤ} (h : tent n z ≠ 0) : |(z : ℝ)| ≤ 18 * n := by
  by_contra! h'
  exact h (max_eq_right (by linarith))

private lemma shift_mem {z u : ℤ} (hu : |(u : ℝ)| ≤ n) (h : tent n (z + u) ≠ 0) :
    z ∈ interval 19 n := by
  have hz := tent_bound h
  rw [Int.cast_add, abs_le] at hz
  rw [abs_le] at hu
  rw [mem_interval, abs_le]
  norm_num
  constructor <;> linarith

private def energy (n : ℕ) := ∑ᶠ z, tent n z ^ 2

private def corr (n : ℕ) (u : ℤ) := ∑ z ∈ interval 19 n, tent n (z + u) * tent n (z - u)

private lemma shifted_energy {u : ℤ} (hu : |(u : ℝ)| ≤ n) :
    ∑ z ∈ interval 19 n, tent n (z + u) ^ 2 = energy n := by
  calc
    _ = ∑ᶠ z, tent n (z + u) ^ 2 := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro z hz
      exact shift_mem hu (fun h => hz (by simp [h]))
    _ = _ := finsum_comp_equiv (Equiv.addRight u) (f := fun z => tent n z ^ 2)

private lemma corr_zero (n : ℕ) : corr n 0 = energy n := by
  simpa only [corr, add_zero, sub_zero, sq] using
    shifted_energy (n := n) (u := 0) (by simp)

private lemma energy_lower (n : ℕ) : 1458 * (n : ℝ) ^ 3 ≤ energy n := by
  have hs : interval 9 n ⊆ interval 19 n := by
    intro z hz
    rw [mem_interval] at hz ⊢
    exact hz.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hm := shifted_energy (n := n) (u := 0) (by simp)
  simp only [add_zero] at hm
  calc
    _ ≤ ∑ _z ∈ interval 9 n, (9 * (n : ℝ)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, interval_card]
      norm_num
      linarith only [sq_nonneg (n : ℝ)]
    _ ≤ ∑ z ∈ interval 9 n, tent n z ^ 2 := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [mem_interval] at hz
      norm_num at hz
      exact (sq_le_sq₀ (by positivity) (le_max_right _ 0)).mpr
        (le_max_of_le_left (by linarith))
    _ ≤ ∑ z ∈ interval 19 n, tent n z ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ = _ := hm

private lemma tent_diff (n : ℕ) (u z : ℤ) :
    (tent n (z + u) - tent n (z - u)) ^ 2 ≤ 4 * (u : ℝ) ^ 2 := by
  have h : |tent n (z + u) - tent n (z - u)| ≤ |2 * (u : ℝ)| := by
    unfold tent
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm]
    push_cast
    exact le_of_eq (congrArg abs (by ring))
  exact (sq_le_sq.mpr h).trans_eq (by ring)

-- The energy loss of a translate is quadratic, not linear, in its shift.
private lemma corr_bounds (hn : 0 < n) {u : ℤ} (hu : |(u : ℝ)| ≤ n) :
    corr n u ≤ energy n ∧
    (18 * (n : ℝ) ^ 2 - (u : ℝ) ^ 2) * energy n ≤ 18 * (n : ℝ) ^ 2 * corr n u := by
  have hm := shifted_energy (n := n) (u := -u) (by simpa using hu)
  simp only [← sub_eq_add_neg] at hm
  have hd : (∑ z ∈ interval 19 n, (tent n (z + u) - tent n (z - u)) ^ 2) =
      2 * energy n - 2 * corr n u := by
    simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, shifted_energy hu, hm, corr]
    ring
  have hl : 0 ≤ 2 * energy n - 2 * corr n u := by
    rw [← hd]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := Finset.sum_le_card_nsmul (interval 19 n) _ _ (fun z _ => tent_diff n u z)
  rw [hd, nsmul_eq_mul, interval_card] at hh
  norm_num at hh
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hloss : energy n - corr n u ≤ 78 * (n : ℝ) * (u : ℝ) ^ 2 := by
    linarith only [hh, mul_le_mul_of_nonneg_right hn' (sq_nonneg (u : ℝ))]
  refine ⟨by linarith only [hl], ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hloss (sq_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_right (energy_lower n) (sq_nonneg (u : ℝ)),
    show 0 ≤ (n : ℝ) ^ 3 * (u : ℝ) ^ 2 by positivity]

private lemma coord_bound {u : Fin m → ℤ} (hu : ∑ i, (u i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2)
    (i : Fin m) : |(u i : ℝ)| ≤ n :=
  abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun j => (u j : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hu) (by positivity)

private lemma product_bound (hn : 0 < n) (u : Fin m → ℤ)
    (hu : ∑ i, (u i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2) :
    17 * (∏ _i : Fin m, energy n) ≤ 18 * ∏ i, corr n (u i) := by
  have hE : 0 ≤ energy n := finsum_nonneg fun _ => sq_nonneg _
  have hC (i : Fin m) : 0 ≤ corr n (u i) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have h (s : Finset (Fin m)) :
      (18 * (n : ℝ) ^ 2 - ∑ i ∈ s, (u i : ℝ) ^ 2) * (∏ _i ∈ s, energy n) ≤
        18 * (n : ℝ) ^ 2 * ∏ i ∈ s, corr n (u i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
      obtain ⟨hc, he⟩ := corr_bounds hn (coord_bound hu i)
      have hsum : 0 ≤ ∑ j ∈ s, (u j : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have step :
          (18 * (n : ℝ) ^ 2 - ((u i : ℝ) ^ 2 + ∑ j ∈ s, (u j : ℝ) ^ 2)) * energy n ≤
          (18 * (n : ℝ) ^ 2 - ∑ j ∈ s, (u j : ℝ) ^ 2) * corr n (u i) := by
        linarith only [he, mul_le_mul_of_nonneg_left hc hsum]
      have he' : 0 ≤ ∏ _j ∈ s, energy n := Finset.prod_nonneg fun _ _ => hE
      linarith only [mul_le_mul_of_nonneg_right step he', mul_le_mul_of_nonneg_left ih (hC i)]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 2 by positivity)
  have he : 0 ≤ ∏ _i : Fin m, energy n := Finset.prod_nonneg fun _ _ => hE
  linarith only [h Finset.univ, mul_le_mul_of_nonneg_right hu he]

private def bump (n : ℕ) (z : Fin m → ℤ) := ∏ i, tent n (z i)

private lemma bump_bound {z : Fin m → ℤ} (h : bump n z ≠ 0) (i : Fin m) :
    |(z i : ℝ)| ≤ 18 * n := by
  unfold bump at h
  exact tent_bound (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))

private lemma bump_finite (m n : ℕ) :
    HasFiniteSupport (fun z : Fin m → ℤ => bump n z) := by
  refine Set.Finite.subset
    (Fintype.piFinset (fun _ : Fin m => interval 18 n)).finite_toSet ?_
  intro z hz
  refine Fintype.mem_piFinset.mpr fun i => mem_interval.mpr ?_
  simpa using bump_bound hz i

private lemma bump_corr (u : Fin m → ℤ) (hu : ∑ i, (u i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2) :
    (∑ᶠ z, bump n (z + u) * bump n (z - u)) = ∏ i, corr n (u i) := by
  let s := Fintype.piFinset (fun _ : Fin m => interval 19 n)
  have hs : support (fun z => bump n (z + u) * bump n (z - u)) ⊆ ↑s := by
    intro z hz
    have h : bump n (z + u) ≠ 0 := fun he => hz (by simp [he])
    unfold bump at h
    exact Fintype.mem_piFinset.mpr fun i =>
      shift_mem (coord_bound hu i) (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp only [bump, Pi.add_apply, Pi.sub_apply, ← Finset.prod_mul_distrib]
  exact Finset.sum_prod_piFinset (interval 19 n)
    (fun i z => tent n (z + u i) * tent n (z - u i))

private lemma bump_mass (m n : ℕ) :
    (∑ᶠ z : Fin m → ℤ, bump n z ^ 2) = ∏ _i : Fin m, energy n := by
  simpa only [add_zero, sub_zero, sq, Pi.zero_apply, corr_zero] using
    bump_corr (n := n) (0 : Fin m → ℤ) (by simp)

private lemma moment_odd [AddCommGroup G] (P f : G → ℝ) (hp : ∀ z, P (-z) = P z)
    (hf : ∀ z, f (-z) = -f z) : moment P f = 0 := by
  have h : -moment P f = moment P f := by
    unfold moment
    rw [← finsum_neg_distrib]
    exact finsum_eq_of_bijective (Equiv.neg G) (Equiv.neg G).bijective fun z => by
      simp only [Equiv.neg_apply, hp, hf, mul_neg]
  linarith

private theorem lattice_signs (hn : 0 < n) (V : Fin n → Fin m → ℤ)
    (hV : ∀ j, ∑ i, (V j i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2) :
    ∃ x : Fin n → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧
      ∀ i, |∑ j, (V j i : ℝ) * x j| ≤ 54 * n := by
  let P := fun z : Fin m → ℤ => bump n z ^ 2
  have hP : HasFiniteSupport P :=
    (bump_finite m n).fun_comp (g := fun t => t ^ 2) (by norm_num)
  have hm : 0 < ∑ᶠ z, P z := by
    unfold P
    rw [bump_mass]
    exact Finset.prod_pos fun _ _ => lt_of_lt_of_le (by positivity) (energy_lower n)
  have ho (j : Fin n) : 2 * (∑ᶠ z, P z) ≤ 3 * ∑ᶠ z, overlap P (V j) z := by
    apply overlap_of_corr _ (bump_finite m n)
    rw [bump_mass, bump_corr (V j) (hV j)]
    exact product_bound hn (V j) (hV j)
  obtain ⟨x, hx, hb⟩ := sign_of_overlap n P hP (fun _ => sq_nonneg _) V ho
  refine ⟨x, hx, fun i => ?_⟩
  have upper (a : ℝ) (ha : |a| = 1) :
      a * (∑ j, (V j i : ℝ) * x j) ≤ 54 * n := by
    let f := fun z : Fin m → ℤ => a * (z i : ℝ)
    have h0 : moment P f = 0 :=
      moment_odd P f (fun _ => by simp [P, bump, tent]) (fun _ => by simp [f])
    have h := hb (fun z => f z - 18 * n) (fun j => a * (V j i : ℝ)) (by
      intro z j
      simp only [f, Pi.add_apply, Int.cast_add]
      ring) (by
      intro z hz
      have hne : bump n z ≠ 0 := fun h => by simp [P, h] at hz
      apply sub_nonpos.mpr
      refine (le_abs_self _).trans ?_
      unfold f
      rw [abs_mul, ha, one_mul]
      exact bump_bound hne i)
    unfold score at h
    rw [moment_sub_const hP, h0] at h
    simp only [mul_assoc a, ← Finset.mul_sum] at h
    apply le_of_mul_le_mul_left _ hm
    linarith only [h]
  exact abs_le.mpr ⟨by linarith only [upper (-1) (by norm_num)],
    by simpa using upper 1 (by norm_num)⟩

-- Truncating toward zero keeps the squared column bound and costs at most
-- one unit per entry before rescaling.
private lemma truncate_entry (a : ℝ) :
    ∃ z : ℤ, (z : ℝ) ^ 2 ≤ a ^ 2 ∧ |a - (z : ℝ)| ≤ 1 := by
  rcases le_total 0 a with ha | ha
  · refine ⟨⌊a⌋, ?_, ?_⟩
    · have h : (0 : ℝ) ≤ ⌊a⌋ := by exact_mod_cast Int.floor_nonneg.mpr ha
      exact (sq_le_sq₀ h ha).mpr (Int.floor_le a)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
      linarith [Int.lt_floor_add_one a]
  · refine ⟨⌈a⌉, ?_, ?_⟩
    · have h : (⌈a⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_nonpos.mpr ha
      rw [sq_le_sq, abs_of_nonpos h, abs_of_nonpos ha]
      exact neg_le_neg (Int.le_ceil a)
    · rw [abs_of_nonpos (sub_nonpos.mpr (Int.le_ceil a))]
      linarith [Int.ceil_lt_add_one a]

end

theorem solution:
    ∃ C : ℝ, 0 < C ∧
    ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ A : Matrix (Fin m) (Fin n) ℝ, (∀ j, ∑ i, A i j ^ 2 ≤ 1) →
    ∃ x : Fin n → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧
      ∀ i, |∑ j, A i j * x j| ≤ C := by
  refine ⟨55, by norm_num, ?_⟩
  intro m n _ hn A hA
  choose V hsq herr using fun (j : Fin n) (i : Fin m) =>
    truncate_entry ((n : ℝ) * A i j)
  have hV (j : Fin n) : ∑ i, (V j i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ i, ((n : ℝ) * A i j) ^ 2 := Finset.sum_le_sum fun i _ => hsq j i
      _ = (n : ℝ) ^ 2 * ∑ i, A i j ^ 2 := by simp only [mul_pow, Finset.mul_sum]
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (hA j)
  obtain ⟨x, hx, hb⟩ := lattice_signs hn V hV
  refine ⟨x, hx, fun i => ?_⟩
  have h : |∑ j, ((n : ℝ) * A i j - (V j i : ℝ)) * x j| ≤ n := by
    calc
      _ ≤ ∑ j, |((n : ℝ) * A i j - (V j i : ℝ)) * x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : |x j| = 1 := by rcases hx j with e | e <;> simp [e]
        rw [abs_mul, hj, mul_one]
        exact herr j i
      _ = _ := by simp
  simp only [sub_mul, mul_assoc (n : ℝ), Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hi := hb i
  rw [abs_le] at h hi ⊢
  constructor <;> apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity) <;>
    linarith only [h, hi]
