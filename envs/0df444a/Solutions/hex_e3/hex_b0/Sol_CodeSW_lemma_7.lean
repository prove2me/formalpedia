-- Prove2me | solution 1 for CodeSW.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:22:41.777308+00:00
-- url     : https://prove2.me/submissions/a02758c6-b8ad-4ca9-988e-a29258df0209

import Definitions.hex_b1.hex_0a.Def_CodeSW_cswKernel
import Definitions.hex_ff.hex_6a.Def_CodeSW_rc
import Definitions.hex_75.hex_b7.Def_mm_mixing

section
open Matrix

noncomputable section
namespace CodeSW.Dev.RC
open MarkovMixing

lemma mem_kerA_iff {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c))
    (x : Fin n → ZMod 2) : x ∈ kerA h A ↔ A ⊆ satChecks h x := by
  unfold kerA satChecks
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx e he
    have := congrFun hx ⟨e, he⟩
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this
  · intro hx
    funext e
    have := hx e.2
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this

open Classical in
lemma card_kerA {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c)) :
    (Finset.univ.filter fun x => x ∈ kerA h A).card = 2 ^ kDim h A := by
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := kerA h A)
  rw [ZMod.card, Fintype.card_subtype] at h1
  exact h1

variable {c n : ℕ}

open Classical in
/-- cluster formation `K : X → Ω` -/
def Kmat (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) : Matrix (Fin n → ZMod 2) (Finset (Fin c)) ℝ :=
  fun x A => if A ⊆ satChecks h x then p ^ A.card * (1 - p) ^ ((satChecks h x).card - A.card) else 0

open Classical in
/-- cluster update `L : Ω → X` -/
def Lmat (h : Matrix (Fin c) (Fin n) (ZMod 2)) : Matrix (Finset (Fin c)) (Fin n → ZMod 2) ℝ :=
  fun A y => if y ∈ kerA h A then ((2 : ℝ) ^ kDim h A)⁻¹ else 0

open Classical in
lemma csw_eq (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    cswKernelP h p = Kmat h p * Lmat h := by
  ext x y
  simp only [cswKernelP, Matrix.mul_apply, Kmat, Lmat]
  have e : (satChecks h x).powerset = Finset.univ.filter (fun A => A ⊆ satChecks h x) := by
    ext A; simp
  rw [e, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  split_ifs <;> simp


lemma K_nonneg (h : Matrix (Fin c) (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (x : Fin n → ZMod 2) (A : Finset (Fin c)) : 0 ≤ Kmat h p x A := by
  unfold Kmat; split_ifs
  · exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  · exact le_refl _

lemma L_nonneg (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c)) (y : Fin n → ZMod 2) :
    0 ≤ Lmat h A y := by
  unfold Lmat; split_ifs
  · positivity
  · exact le_refl _

lemma K_rowsum (h : Matrix (Fin c) (Fin n) (ZMod 2)) {p : ℝ} (x : Fin n → ZMod 2) :
    ∑ A, Kmat h p x A = 1 := by
  classical
  have e : (satChecks h x).powerset = Finset.univ.filter (fun A => A ⊆ satChecks h x) := by
    ext A; simp
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (satChecks h x)
  rw [e, Finset.sum_filter] at this
  simp only [Kmat]
  rw [this]; simp

lemma L_rowsum (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c)) :
    ∑ y, Lmat h A y = 1 := by
  classical
  simp only [Lmat]
  rw [← Finset.sum_filter, Finset.sum_const, card_kerA, nsmul_eq_mul]
  simp


lemma hw_eq (h : Matrix (Fin c) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    hammingWeight (h *ᵥ y) = c - (satChecks h y).card := by
  classical
  unfold hammingWeight satChecks
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
    (fun e => (h *ᵥ y) e = 0)
  simp only [Finset.card_univ, Fintype.card_fin, ne_eq] at this ⊢
  omega

lemma card_sat_le (h : Matrix (Fin c) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    (satChecks h y).card ≤ c := by
  calc (satChecks h y).card ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_le_univ _
    _ = c := by simp

lemma gibbs_w (h : Matrix (Fin c) (Fin n) (ZMod 2)) (β : ℝ) (y : Fin n → ZMod 2) :
    Real.exp (-2 * β * (hammingWeight (h *ᵥ y) : ℝ)) = (1 - bondProb β) ^ (c - (satChecks h y).card) := by
  rw [hw_eq]
  unfold bondProb
  rw [sub_sub_cancel, ← Real.exp_nat_mul]
  congr 1; ring

open Classical in
lemma G1 (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (y : Fin n → ZMod 2) :
    ∑ A, rcWeight h p A * Lmat h A y = (1 - p) ^ (c - (satChecks h y).card) := by
  have e : (satChecks h y).powerset = Finset.univ.filter (fun A => A ⊆ satChecks h y) := by
    ext A; simp
  have h1 : ∀ A : Finset (Fin c), rcWeight h p A * Lmat h A y =
      if A ⊆ satChecks h y then p ^ A.card * (1 - p) ^ (c - A.card) else 0 := by
    intro A
    unfold rcWeight Lmat
    simp only [mem_kerA_iff h A y]
    by_cases hy : A ⊆ satChecks h y
    · simp only [hy, if_true]
      have : (2 : ℝ) ^ kDim h A ≠ 0 := by positivity
      field_simp
    · simp [hy]
  simp_rw [h1]
  rw [← Finset.sum_filter, ← e]
  have h2 := Finset.sum_pow_mul_eq_add_pow p (1 - p) (satChecks h y)
  have h3 : ∀ A ∈ (satChecks h y).powerset, p ^ A.card * (1 - p) ^ (c - A.card) =
      (1 - p) ^ (c - (satChecks h y).card) * (p ^ A.card * (1 - p) ^ ((satChecks h y).card - A.card)) := by
    intro A hA
    have hA' := Finset.card_le_card (Finset.mem_powerset.mp hA)
    have hc := card_sat_le h y
    have : c - A.card = (c - (satChecks h y).card) + ((satChecks h y).card - A.card) := by omega
    rw [this, pow_add]; ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, h2]
  simp


lemma Zr_eq (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    ∑ B, rcWeight h p B = ∑ y, (1 - p) ^ (c - (satChecks h y).card) := by
  classical
  calc ∑ B, rcWeight h p B = ∑ B, rcWeight h p B * ∑ y, Lmat h B y := by
        simp [L_rowsum]
    _ = ∑ y, ∑ B, rcWeight h p B * Lmat h B y := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl (fun y _ => G1 h p y)

lemma phiL (h : Matrix (Fin c) (Fin n) (ZMod 2)) (β : ℝ) (y : Fin n → ZMod 2) :
    gibbs h β y = ∑ B, rc h (bondProb β) B * Lmat h B y := by
  classical
  unfold gibbs rc
  simp_rw [gibbs_w]
  rw [Zr_eq]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, G1]

lemma gibbsK (h : Matrix (Fin c) (Fin n) (ZMod 2)) (β : ℝ) (A : Finset (Fin c)) :
    rc h (bondProb β) A = ∑ y, gibbs h β y * Kmat h (bondProb β) y A := by
  classical
  unfold gibbs rc
  simp_rw [gibbs_w]
  rw [Zr_eq]
  set p := bondProb β
  set Z := ∑ y, (1 - p) ^ (c - (satChecks h y).card) with hZ
  have h1 : ∀ y, (1 - p) ^ (c - (satChecks h y).card) * Kmat h p y A =
      (p ^ A.card * (1 - p) ^ (c - A.card)) * (if y ∈ kerA h A then 1 else 0) := by
    intro y
    unfold Kmat
    rw [mem_kerA_iff]
    by_cases hy : A ⊆ satChecks h y
    · simp only [hy, if_true, mul_one]
      have hA' := Finset.card_le_card hy
      have hc := card_sat_le h y
      have : c - A.card = (c - (satChecks h y).card) + ((satChecks h y).card - A.card) := by omega
      rw [this, pow_add]; ring
    · simp [hy]
  calc rcWeight h p A / Z
      = (∑ y, (p ^ A.card * (1 - p) ^ (c - A.card)) * (if y ∈ kerA h A then 1 else 0)) / Z := by
        congr 1
        rw [← Finset.mul_sum, Finset.sum_boole]
        have := card_kerA h A
        unfold rcWeight
        rw [this]
        push_cast; ring
    _ = ∑ y, (1 - p) ^ (c - (satChecks h y).card) / Z * Kmat h p y A := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← h1 y]; ring

end CodeSW.Dev.RC

namespace CodeSW

end CodeSW
end
end

section
open Matrix

noncomputable section
namespace CodeSW.Dev.L7

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma rowsum_pow {P : Matrix X X ℝ} (hP : ∀ x, ∑ y, P x y = 1) (t : ℕ) (x : X) :
    ∑ y, (P ^ t) x y = 1 := by
  induction t generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP, mul_one]
    exact ih x

lemma doeblin {P : Matrix X X ℝ} (η : ℝ) (hη : ∀ x y, η ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (u : X → ℝ) (hu : ∑ x, u x = 0) :
    ∑ y, |∑ x, u x * P x y| ≤ (1 - Fintype.card X * η) * ∑ x, |u x| := by
  have h1 : ∀ y, |∑ x, u x * P x y| ≤ ∑ x, |u x| * (P x y - η) := by
    intro y
    have : ∑ x, u x * P x y = ∑ x, u x * (P x y - η) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu, zero_mul, sub_zero]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hη x y))]
  refine (Finset.sum_le_sum (fun y _ => h1 y)).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl (fun x _ => ?_))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hrow x]
  simp [mul_comm]


lemma converge [Nonempty X] {P : Matrix X X ℝ} {π : X → ℝ} (η : ℝ) (hη0 : 0 < η)
    (hη : ∀ x y, η ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hπ : Matrix.vecMul π P = π) (hπ1 : ∑ y, π y = 1) (hπ0 : ∀ y, 0 ≤ π y) (hP0 : ∀ x y, 0 ≤ P x y)
    (x0 y : X) :
    Filter.Tendsto (fun T : ℕ => (P ^ T) x0 y) Filter.atTop (nhds (π y)) := by
  set κ : ℝ := Fintype.card X * η with hκ
  have hκ0 : 0 < κ := by
    have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    positivity
  have hκ1 : κ ≤ 1 := by
    have h1 : ∑ y, η ≤ ∑ y, P x0 y := Finset.sum_le_sum (fun y _ => hη x0 y)
    rw [hrow x0] at h1
    simpa [hκ] using h1
  set N : ℕ → ℝ := fun T => ∑ z, |(P ^ T) x0 z - π z| with hN
  have hstep : ∀ T, N (T + 1) ≤ (1 - κ) * N T := by
    intro T
    have hu : ∑ z, ((P ^ T) x0 z - π z) = 0 := by
      rw [Finset.sum_sub_distrib, rowsum_pow hrow T x0, hπ1]; ring
    have e : ∀ z, (P ^ (T + 1)) x0 z - π z = ∑ x, ((P ^ T) x0 x - π x) * P x z := by
      intro z
      have h2 : π z = ∑ x, π x * P x z := by
        have := congrFun hπ z
        simpa [Matrix.vecMul, dotProduct] using this.symm
      rw [pow_succ, Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => sub_mul _ _ _),
        Finset.sum_sub_distrib]
      rw [← h2]
    have := doeblin η hη hrow (fun z => (P ^ T) x0 z - π z) hu
    simp only [hN, e]
    exact this
  have hbound : ∀ T, N T ≤ (1 - κ) ^ T * N 0 := by
    intro T
    induction T with
    | zero => simp
    | succ n ih =>
      calc N (n + 1) ≤ (1 - κ) * N n := hstep n
        _ ≤ (1 - κ) * ((1 - κ) ^ n * N 0) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - κ) ^ (n + 1) * N 0 := by ring
  have hlim : Filter.Tendsto (fun T : ℕ => (1 - κ) ^ T * N 0) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - κ) (by linarith) (by linarith)
    simpa using this.mul_const (N 0)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun T => dist_nonneg) (fun T => ?_) hlim
  rw [Real.dist_eq]
  refine le_trans ?_ (hbound T)
  exact Finset.single_le_sum (f := fun z => |(P ^ T) x0 z - π z|) (fun z _ => abs_nonneg _) (Finset.mem_univ y)


open CodeSW.Dev.RC in
lemma part1 {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (β : ℝ) (hβ : 0 ≤ β) (x0 y : Fin n → ZMod 2) :
    Filter.Tendsto (fun T : ℕ => (cswKernel h β ^ T) x0 y) Filter.atTop (nhds (gibbs h β y)) := by
  classical
  have hp1 : bondProb β < 1 := by
    have : 0 < Real.exp (-2 * β) := Real.exp_pos _
    unfold bondProb; linarith
  have hp0 : 0 ≤ bondProb β := by
    have : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    unfold bondProb; linarith
  set p := bondProb β with hp
  have hcsw : cswKernel h β = Kmat h p * Lmat h := csw_eq h p
  have hrow : ∀ x, ∑ y, (Kmat h p * Lmat h) x y = 1 := by
    intro x
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, L_rowsum, mul_one]
    exact K_rowsum h x
  have hP0 : ∀ x y, 0 ≤ (Kmat h p * Lmat h) x y := fun x y => by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg (fun A _ => mul_nonneg (K_nonneg h hp0 hp1.le x A) (L_nonneg h A y))
  set η : ℝ := (1 - p) ^ c * ((2 : ℝ) ^ kDim h ∅)⁻¹ with hη
  have hη0 : 0 < η := by
    have : 0 < 1 - p := by linarith
    positivity
  have hηle : ∀ x y, η ≤ (Kmat h p * Lmat h) x y := by
    intro x y
    simp only [Matrix.mul_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun A => Kmat h p x A * Lmat h A y)
      (fun A _ => mul_nonneg (K_nonneg h hp0 hp1.le x A) (L_nonneg h A y)) (Finset.mem_univ ∅))
    unfold Kmat Lmat
    have hk : y ∈ kerA h ∅ := (mem_kerA_iff h ∅ y).2 (Finset.empty_subset _)
    simp only [Finset.empty_subset, if_true, hk, Finset.card_empty, pow_zero, one_mul, tsub_zero]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by linarith) (by linarith) (card_sat_le h x)) (by positivity)
  have hstat : Matrix.vecMul (gibbs h β) (Kmat h p * Lmat h) = gibbs h β := by
    rw [← Matrix.vecMul_vecMul]
    have h1 : Matrix.vecMul (gibbs h β) (Kmat h p) = rc h p := by
      funext A; rw [gibbsK h β A]; rfl
    rw [h1]
    funext y
    rw [phiL h β y]; rfl
  have hg0 : ∀ y, 0 ≤ gibbs h β y := fun y => by
    unfold gibbs
    exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
  have hg1 : ∑ y, gibbs h β y = 1 := by
    unfold gibbs
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  rw [hcsw]
  exact converge η hη0 hηle hrow hstat hg1 hg0 hP0 x0 y


section part2
open CodeSW.Dev.RC
variable {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2))

open Classical in
lemma K1 (x : Fin n → ZMod 2) (A : Finset (Fin c)) :
    Kmat h 1 x A = if A = satChecks h x then 1 else 0 := by
  unfold Kmat
  by_cases hA : A = satChecks h x
  · subst hA; simp
  · by_cases hs : A ⊆ satChecks h x
    · have : A.card < (satChecks h x).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hA⟩)
      simp [hA, hs, zero_pow (show (satChecks h x).card - A.card ≠ 0 by omega)]
    · simp [hA, hs]

open Classical in
lemma P1_eq (x y : Fin n → ZMod 2) : cswKernelP h 1 x y = Lmat h (satChecks h x) y := by
  rw [csw_eq h 1, Matrix.mul_apply]
  simp_rw [K1]
  simp

lemma L_le_one (A : Finset (Fin c)) (y : Fin n → ZMod 2) : Lmat h A y ≤ 1 := by
  calc Lmat h A y ≤ ∑ z, Lmat h A z :=
        Finset.single_le_sum (f := fun z => Lmat h A z) (fun z _ => L_nonneg h A z) (Finset.mem_univ y)
    _ = 1 := L_rowsum h A

lemma L_univ_zero (y : Fin n → ZMod 2) (hy : y ∉ kerA h Finset.univ) : Lmat h Finset.univ y = 0 := by
  unfold Lmat; simp [hy]

lemma sat_univ (x : Fin n → ZMod 2) (hx : x ∈ kerA h Finset.univ) : satChecks h x = Finset.univ := by
  have := (mem_kerA_iff h Finset.univ x).1 hx
  exact Finset.eq_univ_of_forall (fun e => this (Finset.mem_univ e))

open Classical in
lemma delta_bound (A : Finset (Fin c)) :
    ((2 : ℝ) ^ n)⁻¹ ≤ ∑ y ∈ Finset.univ.filter (fun y => y ∈ kerA h Finset.univ), Lmat h A y := by
  classical
  have h1 : ∀ y ∈ Finset.univ.filter (fun y => y ∈ kerA h Finset.univ), Lmat h A y = ((2 : ℝ) ^ kDim h A)⁻¹ := by
    intro y hy
    have hy' : y ∈ kerA h Finset.univ := (Finset.mem_filter.mp hy).2
    have : y ∈ kerA h A := (mem_kerA_iff h A y).2 (fun e he => ((mem_kerA_iff h Finset.univ y).1 hy') (Finset.mem_univ e))
    unfold Lmat; simp [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hcard : 1 ≤ (Finset.univ.filter (fun y => y ∈ kerA h Finset.univ)).card := by
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    push_neg
    exact ⟨0, Finset.mem_univ _, Submodule.zero_mem _⟩
  have hk : (2 : ℝ) ^ kDim h A ≤ 2 ^ n := by
    have := card_kerA h A
    have h2 : (Finset.univ.filter fun x => x ∈ kerA h A).card ≤ Fintype.card (Fin n → ZMod 2) :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h3 : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
    rw [this, h3] at h2
    exact_mod_cast h2
  have hc : (1 : ℝ) ≤ (Finset.univ.filter (fun y => y ∈ kerA h Finset.univ)).card := by exact_mod_cast hcard
  calc ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ kDim h A)⁻¹ := inv_anti₀ (by positivity) hk
    _ = 1 * ((2 : ℝ) ^ kDim h A)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)


open Classical in
lemma part2 (x0 y : Fin n → ZMod 2) :
    Filter.Tendsto (fun T : ℕ => (cswKernelP h 1 ^ T) x0 y) Filter.atTop
      (nhds (Lmat h Finset.univ y)) := by
  set P := cswKernelP h 1 with hP
  set X0 : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun z => z ∈ kerA h Finset.univ) with hX0
  set δ : ℝ := ((2 : ℝ) ^ n)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hrow : ∀ x, ∑ y, P x y = 1 := fun x => by
    rw [hP]; simp_rw [P1_eq]; exact L_rowsum h _
  have hP0 : ∀ x y, 0 ≤ P x y := fun x y => by rw [hP, P1_eq]; exact L_nonneg h _ _
  have hPX0 : ∀ z, z ∈ kerA h Finset.univ → ∀ y, P z y = Lmat h Finset.univ y := by
    intro z hz y; rw [hP, P1_eq, sat_univ h z hz]
  have hδP : ∀ z, δ ≤ ∑ y ∈ X0, P z y := by
    intro z; simp_rw [hP, P1_eq]; exact delta_bound h _
  set a : ℕ → ℝ := fun T => ∑ z ∈ Finset.univ.filter (fun z => z ∉ kerA h Finset.univ), (P ^ T) x0 z with ha
  have hnn : ∀ T z, 0 ≤ (P ^ T) x0 z := fun T z => by
    induction T generalizing z with
    | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg (fun w _ => mul_nonneg (ih w) (hP0 w z))
  have hstep : ∀ T, a (T + 1) ≤ (1 - δ) * a T := by
    intro T
    have e : a (T + 1) = ∑ z, (P ^ T) x0 z * ∑ y ∈ Finset.univ.filter (fun y => y ∉ kerA h Finset.univ), P z y := by
      simp only [ha, pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [e, ha, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∉ kerA h Finset.univ)]
    have h0 : ∑ z ∈ Finset.univ.filter (fun z => ¬ (z ∉ kerA h Finset.univ)), (P ^ T) x0 z *
        ∑ y ∈ Finset.univ.filter (fun y => y ∉ kerA h Finset.univ), P z y = 0 := by
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hz' : z ∈ kerA h Finset.univ := by simpa using hz
      rw [Finset.sum_eq_zero, mul_zero]
      intro y hy
      rw [hPX0 z hz']
      exact L_univ_zero h y (Finset.mem_filter.mp hy).2
    rw [h0, add_zero]
    refine Finset.sum_le_sum (fun z hz => ?_)
    have hz' : z ∉ kerA h Finset.univ := (Finset.mem_filter.mp hz).2
    have hcompl : ∑ y ∈ Finset.univ.filter (fun y => y ∉ kerA h Finset.univ), P z y = 1 - ∑ y ∈ X0, P z y := by
      rw [← hrow z, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∉ kerA h Finset.univ)]
      simp [hX0]
    rw [hcompl]
    have := hδP z
    nlinarith [hnn T z, this]
  have hbound : ∀ T, a T ≤ (1 - δ) ^ T * a 0 := by
    intro T
    induction T with
    | zero => simp
    | succ m ih =>
      have hδ1 : δ ≤ 1 := by
        have := hδP x0
        have h2 : ∑ y ∈ X0, P x0 y ≤ ∑ y, P x0 y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hP0 x0 y)
        rw [hrow] at h2; linarith
      calc a (m + 1) ≤ (1 - δ) * a m := hstep m
        _ ≤ (1 - δ) * ((1 - δ) ^ m * a 0) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - δ) ^ (m + 1) * a 0 := by ring
  have hδ1 : δ ≤ 1 := by
    have := hδP x0
    have h2 : ∑ y ∈ X0, P x0 y ≤ ∑ y, P x0 y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hP0 x0 y)
    rw [hrow] at h2; linarith
  have hlim : Filter.Tendsto (fun T : ℕ => (1 - δ) ^ T * a 0) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ) (by linarith) (by linarith)
    simpa using this.mul_const (a 0)
  have hdiff : ∀ T, |(P ^ (T + 1)) x0 y - Lmat h Finset.univ y| ≤ a T := by
    intro T
    have hsum1 : ∑ z, (P ^ T) x0 z = 1 := rowsum_pow hrow T x0
    have e : (P ^ (T + 1)) x0 y - Lmat h Finset.univ y =
        ∑ z, (P ^ T) x0 z * (P z y - Lmat h Finset.univ y) := by
      rw [pow_succ, Matrix.mul_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∉ kerA h Finset.univ)]
    have h0 : ∑ z ∈ Finset.univ.filter (fun z => ¬ (z ∉ kerA h Finset.univ)),
        |(P ^ T) x0 z * (P z y - Lmat h Finset.univ y)| = 0 := by
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hz' : z ∈ kerA h Finset.univ := by simpa using hz
      rw [hPX0 z hz' y]; simp
    rw [h0, add_zero]
    refine Finset.sum_le_sum (fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (hnn T z)]
    have h1 : |P z y - Lmat h Finset.univ y| ≤ 1 := by
      rw [abs_le]
      have a1 : P z y ≤ 1 := by rw [hP, P1_eq]; exact L_le_one h _ _
      have a2 := hP0 z y
      have a3 := L_le_one h Finset.univ y
      have a4 := L_nonneg h Finset.univ y
      constructor <;> linarith
    calc (P ^ T) x0 z * |P z y - Lmat h Finset.univ y| ≤ (P ^ T) x0 z * 1 :=
          mul_le_mul_of_nonneg_left h1 (hnn T z)
      _ = _ := mul_one _
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun T => dist_nonneg) (fun T => ?_) hlim
  rw [Real.dist_eq]
  exact (hdiff T).trans (hbound T)

end part2

end CodeSW.Dev.L7

namespace CodeSW
open Matrix in
open Classical in
theorem chk_lemma_7 {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) :
    (∀ β : ℝ, 0 ≤ β → ∀ x₀ y : Fin n → ZMod 2,
      Filter.Tendsto (fun T : ℕ => (cswKernel h β ^ T) x₀ y) Filter.atTop
        (nhds (gibbs h β y))) ∧
    (∀ x₀ y : Fin n → ZMod 2,
      Filter.Tendsto (fun T : ℕ => (cswKernelP h 1 ^ T) x₀ y) Filter.atTop
        (nhds (if y ∈ kerA h Finset.univ then ((2 : ℝ) ^ kDim h Finset.univ)⁻¹ else 0))) :=
  ⟨fun β hβ x₀ y => CodeSW.Dev.L7.part1 h β hβ x₀ y, fun x₀ y => CodeSW.Dev.L7.part2 h x₀ y⟩

end CodeSW
end
end

theorem solution : type_of% @CodeSW.chk_lemma_7 := @CodeSW.chk_lemma_7
