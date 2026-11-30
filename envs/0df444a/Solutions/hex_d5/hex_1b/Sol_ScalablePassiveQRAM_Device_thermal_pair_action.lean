-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.thermal_pair_action
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:58:09.265932+00:00
-- url     : https://prove2.me/submissions/5179fbe1-180c-4705-8840-90cccf47d9da

import Theorems.hex_bc.hex_a3.Thm_ScalablePassiveQRAM_Device_two_address_separation
import Theorems.hex_f5.hex_a0.Thm_ScalablePassiveQRAM_Device_deterministic_transfer
import Theorems.hex_dc.hex_b2.Thm_ScalablePassiveQRAM_Device_final_history
import Theorems.hex_e4.hex_91.Thm_ScalablePassiveQRAM_Device_matrix_exp_toolkit
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section

namespace ScalablePassiveQRAM.Device.ThermPair
open ScalablePassiveQRAM.Device
local instance thPairSDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thPairSDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

abbrev PB (n : ℕ) (x y : Address n) := (Path n × Bool) × OutsideBasis n x y

def Kout (n : ℕ) (Ω Δ : ℝ) (D : Database n) (x y : Address n) : Op (OutsideBasis n x y) :=
  outsideH n Ω D x y + outsideP n Δ x y

def Pth (n : ℕ) (Ω : ℝ) (x y : Address n) : Op (PB n x y) :=
  fun t t' => if t.1.2 = t'.1.2 ∧ t.2 = t'.2 then pathHamiltonian (length n) Ω t.1.1 t'.1.1 else 0

def Out (n : ℕ) (Ω Δ : ℝ) (D : Database n) (x y : Address n) : Op (PB n x y) :=
  fun t t' => if t.1 = t'.1 then Kout n Ω Δ D x y t.2 t'.2 else 0

lemma gen_split (n : ℕ) (Ω Δ : ℝ) (D : Database n) (x y : Address n) :
    pairGenerator n Ω D x y + pairPinning n Δ x y =
      Pth n Ω x y + Out n Ω Δ D x y + ((((n+2 : ℕ) : ℝ) * Δ : ℝ) : ℂ) • (1 : Op (PB n x y)) := by
  ext t t'
  simp only [pairGenerator, pairPinning, Pth, Out, Kout, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs <;> push_cast <;> ring

/-- `A*V = V*B` -/
lemma Pth_comm_Out (n : ℕ) (Ω Δ : ℝ) (D : Database n) (x y : Address n) :
    Pth n Ω x y * Out n Ω Δ D x y = Out n Ω Δ D x y * Pth n Ω x y := by
  ext ⟨⟨j, c⟩, o⟩ ⟨⟨j', c'⟩, o'⟩
  simp only [Matrix.mul_apply, Pth, Out]
  rw [Finset.sum_eq_single ((j', c), o), Finset.sum_eq_single ((j, c'), o')]
  · by_cases h1 : c = c'
    · subst h1
      by_cases h2 : j = j' <;> by_cases h3 : o = o' <;> simp [h2, h3, mul_comm]
    · simp [h1]
  · rintro ⟨⟨j2, c2⟩, o2⟩ _ hs
    by_cases h : (j, c) = (j2, c2)
    · have : ¬ (c2 = c' ∧ o2 = o') := by
        rintro ⟨rfl, rfl⟩; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hs rfl
      simp [this]
    · simp [h]
  · simp
  · rintro ⟨⟨j2, c2⟩, o2⟩ _ hs
    by_cases h : c = c2 ∧ o = o2
    · have : ¬ (j2, c2) = (j', c') := by
        intro h'; obtain ⟨rfl, rfl⟩ := h; simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'; exact hs rfl
      simp [this]
    · simp [h]
  · simp


lemma conj_comm_fixed {a : Type} [Fintype a] [DecidableEq a] (H A : Op a) (hH : H.IsHermitian)
    (hA : A * H = H * A) (t : ℝ) : evolve H t * A * (evolve H t)ᴴ = A := by
  obtain ⟨_, E2, _, E4, _, _⟩ := matrix_exp_toolkit
  rw [E4 H A t hA.symm, Matrix.mul_assoc, (E2 H t hH).2, Matrix.mul_one]

def Vb (n : ℕ) (x y : Address n) (b : Bool) (o : OutsideBasis n x y) : Matrix (PB n x y) (Path n) ℂ :=
  Matrix.of fun t j => if t = ((j, b), o) then 1 else 0

def Ablk (n : ℕ) (x y : Address n) (b b' : Bool) (ω : Op (OutsideBasis n x y)) (j : Path n) :
    Op (PB n x y) :=
  Matrix.of fun t t' => if t.1 = (j, b) ∧ t'.1 = (j, b') then ω t.2 t'.2 else 0

lemma inner_apply (n : ℕ) (x y : Address n) (b b' : Bool) (o o' : OutsideBasis n x y) (j : Path n)
    (t t' : PB n x y) :
    (Vb n x y b o * Matrix.vecMulVec (ket j) (star (ket j)) * (Vb n x y b' o')ᴴ) t t' =
      if t = ((j, b), o) ∧ t' = ((j, b'), o') then 1 else 0 := by
  simp only [Vb, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, ket, Pi.star_apply, apply_ite star, star_one, star_zero, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  obtain ⟨⟨i, c⟩, p⟩ := t
  obtain ⟨⟨i', c'⟩, p'⟩ := t'
  simp only [Prod.mk.injEq]
  by_cases h1 : c = b ∧ p = o
  · by_cases h2 : c' = b' ∧ p' = o'
    · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
      simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and, eq_comm]
      split_ifs <;> rfl
    · rw [if_neg (fun h => h2 ⟨h.2.1.2, h.2.2⟩)]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      rw [if_neg (fun h => h2 ⟨h.1.2, h.2⟩)]
  · rw [Finset.sum_eq_zero]
    · simp only [and_assoc] at *; rw [if_neg]; tauto
    · intro l _
      rw [Finset.sum_eq_zero]
      · simp
      · intro k _; split_ifs with h <;> simp_all

lemma Ablk_eq_sum (n : ℕ) (x y : Address n) (b b' : Bool) (ω : Op (OutsideBasis n x y)) (j : Path n) :
    Ablk n x y b b' ω j = ∑ o, ∑ o', ω o o' •
      (Vb n x y b o * Matrix.vecMulVec (ket j) (star (ket j)) * (Vb n x y b' o')ᴴ) := by
  ext ⟨⟨i, c⟩, p⟩ ⟨⟨i', c'⟩, p'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, inner_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Ablk, Matrix.of_apply]
  rw [Finset.sum_eq_single p, Finset.sum_eq_single p']
  · simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  · intro o' _ ho; simp [Ne.symm ho]
  · simp
  · intro o _ ho
    refine Finset.sum_eq_zero (fun o' _ => ?_)
    simp [Ne.symm ho]
  · simp

lemma onQubit_herm {n : ℕ} (q : Qubit n) (A : Op Bool) (hA : A.IsHermitian) :
    (onQubit q A).IsHermitian := by
  ext u v
  simp only [onQubit, Matrix.conjTranspose_apply]
  by_cases h : ∀ r, r ≠ q → u r = v r
  · have h' : ∀ r, r ≠ q → v r = u r := fun r hr => (h r hr).symm
    rw [if_pos h', if_pos h]
    have := congrFun (congrFun hA (u q)) (v q)
    simpa [Matrix.conjTranspose_apply] using this
  · have h' : ¬ ∀ r, r ≠ q → v r = u r := fun h2 => h (fun r hr => (h2 r hr).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma number_herm {n : ℕ} (q : Qubit n) : (number q).IsHermitian := by
  apply onQubit_herm
  ext i j
  simp [outer, ket, Matrix.conjTranspose_apply]
  split_ifs <;> simp

lemma herm_real_smul {a : Type} (c : ℝ) (M : Op a) (hM : M.IsHermitian) :
    ((c : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_smul, hM]; simp

lemma herm_list_sum {a : Type} (l : List (Op a)) (h : ∀ M ∈ l, M.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil => simp
  | cons M t ih =>
    rw [List.sum_cons]
    exact (h M (by simp)).add (ih (fun N hN => h N (by simp [hN])))

lemma hamiltonian_herm (n : ℕ) (Ω : ℝ) : (hamiltonian n Ω).IsHermitian := by
  unfold hamiltonian
  apply herm_list_sum
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨j, -, rfl⟩ := hM
  apply herm_list_sum
  intro N hN
  simp only [List.mem_map] at hN
  obtain ⟨t, -, rfl⟩ := hN
  unfold interaction
  apply herm_real_smul
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

lemma pinning_herm (n : ℕ) (Δ : ℝ) : (pinning n Δ).IsHermitian := by
  unfold pinning
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have := herm_real_smul (Δ * pinningWeight q) (number q) (number_herm q)
  push_cast at this
  exact this

lemma physical_herm (n : ℕ) (Ω Δ : ℝ) : (physicalHamiltonian n Ω Δ).IsHermitian :=
  (hamiltonian_herm n Ω).add (pinning_herm n Δ)

lemma sectorMatrix_herm (n : ℕ) (D : Database n) (A : Op (Basis n)) (hA : A.IsHermitian) :
    (sectorMatrix n D A).IsHermitian := by
  ext i j
  simp only [sectorMatrix, Matrix.conjTranspose_apply]
  have := congrFun (congrFun hA (assemble n i.1 i.2 D)) (assemble n j.1 j.2 D)
  simpa [Matrix.conjTranspose_apply] using this

lemma sector_herm (n : ℕ) (Ω Δ : ℝ) (D : Database n) :
    (sectorHamiltonian n Ω Δ D).IsHermitian :=
  sectorMatrix_herm n D _ (physical_herm n Ω Δ)


lemma Kout_herm (n : ℕ) (Ω Δ : ℝ) (D : Database n) (x y : Address n) :
    (Kout n Ω Δ D x y).IsHermitian := by
  have hH := sectorMatrix_herm n D _ (hamiltonian_herm n Ω)
  refine Matrix.IsHermitian.add ?_ ?_
  · ext a b
    simp only [outsideH, Matrix.conjTranspose_apply]
    have := congrFun (congrFun hH ((fun _ => false), outsideConfig n x y a))
      ((fun _ => false), outsideConfig n x y b)
    simp only [Matrix.conjTranspose_apply] at this
    exact this
  · ext a b
    simp only [outsideP, Matrix.conjTranspose_apply]
    by_cases h : a = b
    · subst h; simp only [if_true, star_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      split_ifs <;> simp [Complex.conj_ofReal]
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]

lemma Out_herm (n : ℕ) (Ω Δ : ℝ) (D : Database n) (x y : Address n) :
    (Out n Ω Δ D x y).IsHermitian := by
  have hK := Kout_herm n Ω Δ D x y
  ext t t'
  simp only [Out, Matrix.conjTranspose_apply]
  by_cases h : t.1 = t'.1
  · rw [if_pos h.symm, if_pos h]
    have := congrFun (congrFun hK t.2) t'.2
    simpa [Matrix.conjTranspose_apply] using this
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma A_comm_Out (n : ℕ) (Ω Δ : ℝ) (D : Database n) (x y : Address n) (b b' : Bool)
    (ω : Op (OutsideBasis n x y)) (hω : ω * Kout n Ω Δ D x y = Kout n Ω Δ D x y * ω) (j : Path n) :
    Ablk n x y b b' ω j * Out n Ω Δ D x y = Out n Ω Δ D x y * Ablk n x y b b' ω j := by
  ext ⟨l, o⟩ ⟨l', o'⟩
  have h := congrFun (congrFun hω o) o'
  simp only [Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, Ablk, Out, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Path n × Bool) (α₂ := OutsideBasis n x y),
    Fintype.sum_prod_type (α₁ := Path n × Bool) (α₂ := OutsideBasis n x y)]
  rw [Finset.sum_eq_single l', Finset.sum_eq_single l]
  · by_cases h1 : l = (j, b) ∧ l' = (j, b')
    · simp only [h1, and_self, if_true, true_and]; exact h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro o2 _; simp only [if_true]; rw [if_neg (by rintro ⟨h2, h3⟩; exact h1 ⟨h2, h3⟩)]; simp
      · intro o2 _; simp only [if_true]; rw [if_neg (by rintro ⟨h2, h3⟩; exact h1 ⟨h2, h3⟩)]; simp
  · intro l2 _ hl; refine Finset.sum_eq_zero (fun o2 _ => ?_); simp [Ne.symm hl]
  · simp
  · intro l2 _ hl; refine Finset.sum_eq_zero (fun o2 _ => ?_); simp [hl]
  · simp

lemma conj_vecMulVec {a : Type} [Fintype a] (P : Op a) (u : a → ℂ) :
    P * Matrix.vecMulVec u (star u) * Pᴴ = Matrix.vecMulVec (P *ᵥ u) (star (P *ᵥ u)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))

lemma pst_conj (n : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) :
    evolve (pathHamiltonian (length n) Ω) (Real.pi / Ω) *
      Matrix.vecMulVec (ket (⟨0, by omega⟩ : Path n)) (star (ket (⟨0, by omega⟩ : Path n))) *
      (evolve (pathHamiltonian (length n) Ω) (Real.pi / Ω))ᴴ =
      Matrix.vecMulVec (ket (⟨length n, by omega⟩ : Path n)) (star (ket (⟨length n, by omega⟩ : Path n))) := by
  have hPST := deterministic_transfer (length n) Ω hΩ
  set τ := Real.pi / Ω
  rw [conj_vecMulVec]
  have h' : evolve (pathHamiltonian (length n) Ω) τ *ᵥ ket (⟨0, by omega⟩ : Path n) =
      Complex.exp (Complex.I * (phase (length n) : ℂ)) • ket (⟨length n, by omega⟩ : Path n) := by
    convert hPST using 2
  rw [h']
  have hu : Complex.exp (Complex.I * (phase (length n) : ℂ)) *
      star (Complex.exp (Complex.I * (phase (length n) : ℂ))) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
      Complex.norm_exp_ofReal_mul_I]; simp
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  calc _ = (Complex.exp (Complex.I * (phase (length n) : ℂ)) *
      star (Complex.exp (Complex.I * (phase (length n) : ℂ)))) *
        (ket (⟨length n, by omega⟩ : Path n) i * star (ket (⟨length n, by omega⟩ : Path n) j)) := by ring
    _ = _ := by rw [hu, one_mul]

lemma path_part (n : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) (x y : Address n) (b b' : Bool)
    (ω : Op (OutsideBasis n x y)) :
    evolve (Pth n Ω x y) (Real.pi / Ω) * Ablk n x y b b' ω ⟨0, by omega⟩ *
      (evolve (Pth n Ω x y) (Real.pi / Ω))ᴴ = Ablk n x y b b' ω ⟨length n, by omega⟩ := by
  obtain ⟨E1, -, -, -, -, -⟩ := matrix_exp_toolkit
  set τ := Real.pi / Ω
  have hE := pst_conj n Ω hΩ
  have hV : ∀ (c' : Bool) (o : OutsideBasis n x y), Pth n Ω x y * Vb n x y c' o =
      Vb n x y c' o * pathHamiltonian (length n) Ω := by
    intro c' o
    ext ⟨⟨i, c2⟩, p⟩ j
    simp only [Matrix.mul_apply, Vb, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul]
    by_cases h : c2 = c' ∧ p = o
    · obtain ⟨rfl, rfl⟩ := h
      rw [Finset.sum_eq_single i]
      · simp [Pth]
      · intro k _ hk
        rw [if_neg]
        intro h'; apply hk; simp only [Prod.mk.injEq] at h'; exact h'.1.1.symm
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [Pth]; rw [if_neg (by simpa using h)]
      · intro k _
        rw [if_neg]
        intro h'; apply h; simp only [Prod.mk.injEq] at h'; exact ⟨h'.1.2, h'.2⟩
  have hP : ∀ (c' : Bool) (o : OutsideBasis n x y), evolve (Pth n Ω x y) τ * Vb n x y c' o =
      Vb n x y c' o * evolve (pathHamiltonian (length n) Ω) τ := fun c' o => E1 _ _ _ τ (hV c' o)
  rw [Ablk_eq_sum, Ablk_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun o' _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc evolve (Pth n Ω x y) τ * (Vb n x y b o *
        Matrix.vecMulVec (ket (⟨0, by omega⟩ : Path n)) (star (ket (⟨0, by omega⟩ : Path n))) *
        (Vb n x y b' o')ᴴ) * (evolve (Pth n Ω x y) τ)ᴴ
      = (evolve (Pth n Ω x y) τ * Vb n x y b o) *
        Matrix.vecMulVec (ket (⟨0, by omega⟩ : Path n)) (star (ket (⟨0, by omega⟩ : Path n))) *
        (evolve (Pth n Ω x y) τ * Vb n x y b' o')ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Vb n x y b o * (evolve (pathHamiltonian (length n) Ω) τ *
        Matrix.vecMulVec (ket (⟨0, by omega⟩ : Path n)) (star (ket (⟨0, by omega⟩ : Path n))) *
        (evolve (pathHamiltonian (length n) Ω) τ)ᴴ) * (Vb n x y b' o')ᴴ := by
          rw [hP, hP]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hE]


lemma W_action (n : ℕ) (Ω Δ : ℝ) (hΩ : 0 < Ω) (D : Database n) (x y : Address n) (b b' : Bool)
    (ω : Op (OutsideBasis n x y)) (hω : ω * Kout n Ω Δ D x y = Kout n Ω Δ D x y * ω) :
    evolve (pairGenerator n Ω D x y + pairPinning n Δ x y) (Real.pi / Ω) *
        Ablk n x y b b' ω ⟨0, by omega⟩ *
      (evolve (pairGenerator n Ω D x y + pairPinning n Δ x y) (Real.pi / Ω))ᴴ =
      Ablk n x y b b' ω ⟨length n, by omega⟩ := by
  obtain ⟨E1, E2, E3, E4, E5, E6⟩ := matrix_exp_toolkit
  set τ := Real.pi / Ω
  set c : ℂ := ((((n+2 : ℕ) : ℝ) * Δ : ℝ) : ℂ)
  have hc3 : (Pth n Ω x y + Out n Ω Δ D x y) * (c • (1 : Op (PB n x y))) =
      (c • (1 : Op (PB n x y))) * (Pth n Ω x y + Out n Ω Δ D x y) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [gen_split, E3 _ _ τ hc3, E3 _ _ τ (Pth_comm_Out n Ω Δ D x y)]
  set A0 := Ablk n x y b b' ω ⟨0, by omega⟩
  have hherm3 : (c • (1 : Op (PB n x y))).IsHermitian := herm_real_smul _ _ (Matrix.isHermitian_one)
  have hA3 : A0 * (c • (1 : Op (PB n x y))) = (c • (1 : Op (PB n x y))) * A0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have step3 := conj_comm_fixed _ A0 hherm3 hA3 τ
  have step2 := conj_comm_fixed _ A0 (Out_herm n Ω Δ D x y) (A_comm_Out n Ω Δ D x y b b' ω hω _) τ
  have e : evolve (Pth n Ω x y) τ * evolve (Out n Ω Δ D x y) τ * evolve (c • (1 : Op (PB n x y))) τ * A0 *
      (evolve (Pth n Ω x y) τ * evolve (Out n Ω Δ D x y) τ * evolve (c • (1 : Op (PB n x y))) τ)ᴴ =
      evolve (Pth n Ω x y) τ * (evolve (Out n Ω Δ D x y) τ *
        (evolve (c • (1 : Op (PB n x y))) τ * A0 * (evolve (c • (1 : Op (PB n x y))) τ)ᴴ) *
        (evolve (Out n Ω Δ D x y) τ)ᴴ) * (evolve (Pth n Ω x y) τ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, step3, step2]
  exact path_part n Ω hΩ x y b b' ω


/-! ## configurations -/

theorem auxbeq (n : ℕ) (a a' : Auxiliary n) :
    ((Sum.inr (Sum.inl a) : Qubit n) == (Sum.inr (Sum.inl a') : Qubit n)) = true ↔ a = a' := by
  rcases a with c | s <;> rcases a' with c' | s'
  · show (c == c') = true ↔ _
    simp
  · show false = true ↔ _
    simp
  · show false = true ↔ _
    simp
  · show (s == s') = true ↔ _
    simp

def starA (n j : ℕ) : Auxiliary n :=
  .inl ⟨⟨j % (length n + 1), Nat.mod_lt _ (by omega)⟩, (fun _ => false, 0)⟩

lemma endpoint_aux (n j : ℕ) (z : Address n) (c : Bool) (D : Database n) (q : Auxiliary n) :
    endpoint n j z c D (.inr (.inl q)) = decide (q = starA n j) := by
  have h : carrierQ n j (fun _ => false) 0 = (.inr (.inl (starA n j)) : Qubit n) := rfl
  simp only [endpoint]
  rw [h]
  rw [Bool.eq_iff_iff, auxbeq]; simp

lemma endpoint_ports (n j : ℕ) (z : Address n) (c : Bool) (D : Database n) :
    (fun q => endpoint n j z c D (.inl q)) = portEncoding n (z, c) := by
  funext ⟨k, c'⟩; simp [endpoint, portEncoding]

lemma schedule_last (n : ℕ) (hn : 1 ≤ n) :
    (schedule n).getLast? = some (.exchange (.address 0) false 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [schedule, List.range_succ_eq_map, List.reverse_cons, List.flatMap_append]
  simp [unload, List.getLast?_append]

lemma layerDepth_length (n : ℕ) (hn : 1 ≤ n) : layerDepth n (length n) = 0 := by
  have h := schedule_last n hn
  rw [List.getLast?_eq_getElem?] at h
  have hpos : 0 < (schedule n).length := by
    rcases Nat.eq_zero_or_pos (schedule n).length with h0 | h0
    · have he : schedule n = [] := List.length_eq_zero_iff.mp h0
      rw [he] at h; simp at h
    · exact h0
  obtain ⟨k, hk⟩ : ∃ k, length n = k + 1 := ⟨length n - 1, by unfold length; omega⟩
  rw [hk, layerDepth]
  have : (schedule n)[k]? = some (.exchange (.address 0) false 0) := by
    have e : (schedule n).length - 1 = k := by unfold length at hk; omega
    rw [← e]; exact h
  rw [this]; rfl

lemma root_mem_fp (n : ℕ) (hn : 1 ≤ n) (z : Address n) (q : Auxiliary n)
    (hq : q ∈ rootCarrier n 0 ∪ rootCarrier n (length n)) :
    (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n z := by
  rcases q with ⟨k, v, s⟩ | w
  · have hk : layerDepth n k = 0 := by
      simp only [rootCarrier, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]; rfl
      · rw [h1]; exact layerDepth_length n hn
    simp only [footprint, Finset.mem_filter, Finset.mem_univ, true_and]
    funext i
    exact absurd i.2 (by omega)
  · simp [rootCarrier] at hq

lemma starA_mem (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j = 0 ∨ j = length n) :
    starA n j ∈ rootCarrier n 0 ∪ rootCarrier n (length n) := by
  simp only [rootCarrier, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, starA]
  rcases hj with rfl | rfl
  · left; simp
  · right; simp


lemma replace_block {q ι : Type} [Fintype q] {_i : DecidableEq q} [Fintype ι] (S : Finset q)
    (c : q → Bool) (g : ι → q → Bool) (ω : ι → ι → ℂ)
    (hg : ∀ o o' s, s ∈ S → g o s = g o' s) :
    replace S c (Matrix.of fun a a' => ∑ o, ∑ o', if a = g o ∧ a' = g o' then ω o o' else 0) =
      Matrix.of fun a a' => ∑ o, ∑ o',
        if a = (fun s => if s ∈ S then c s else g o s) ∧
          a' = (fun s => if s ∈ S then c s else g o' s) then ω o o' else 0 := by
  classical
  ext u v
  unfold replace
  simp only [Matrix.of_apply]
  by_cases hu : ∀ s ∈ S, u s = c s ∧ v s = c s
  · rw [if_pos hu, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o' _ => ?_)
    by_cases h : u = (fun s => if s ∈ S then c s else g o s) ∧
        v = (fun s => if s ∈ S then c s else g o' s)
    · rw [if_pos h]
      rw [Finset.sum_eq_single (fun s => g o s.1)]
      · rw [if_pos]
        constructor
        · funext s; by_cases hs : s ∈ S
          · simp [hs]
          · simp only [hs, dif_neg, not_false_eq_true]; rw [h.1]; simp [hs]
        · funext s; by_cases hs : s ∈ S
          · simp [hs, hg o o' s hs]
          · simp only [hs, dif_neg, not_false_eq_true]; rw [h.2]; simp [hs]
      · intro w _ hw
        rw [if_neg]
        rintro ⟨h1, -⟩
        apply hw
        funext ⟨s, hs⟩
        have := congrFun h1 s
        simp only [hs, dif_pos] at this
        exact this
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply h
      constructor
      · funext s; by_cases hs : s ∈ S
        · simp [hs, (hu s hs).1]
        · have := congrFun h1 s; simp only [hs, dif_neg, not_false_eq_true] at this; simp [hs, this]
      · funext s; by_cases hs : s ∈ S
        · simp [hs, (hu s hs).2]
        · have := congrFun h2 s; simp only [hs, dif_neg, not_false_eq_true] at this; simp [hs, this]
  · rw [if_neg hu]
    symm
    refine Finset.sum_eq_zero (fun o _ => Finset.sum_eq_zero (fun o' _ => ?_))
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hu
    intro s hs
    rw [h1, h2]; simp [hs]

lemma replace_block' {q ι : Type} [Fintype q] {_i : DecidableEq q} [Fintype ι] (S : Finset q)
    (c : q → Bool) (g g' : ι → q → Bool) (ω : ι → ι → ℂ)
    (hg : ∀ o o' s, s ∈ S → g o s = g o' s)
    (h1 : ∀ o s, s ∈ S → c s = g' o s) (h2 : ∀ o s, s ∉ S → g o s = g' o s) :
    replace S c (Matrix.of fun a a' => ∑ o, ∑ o', if a = g o ∧ a' = g o' then ω o o' else 0) =
      Matrix.of fun a a' => ∑ o, ∑ o', if a = g' o ∧ a' = g' o' then ω o o' else 0 := by
  have e : g' = fun o => (fun s => if s ∈ S then c s else g o s) := by
    funext o s
    split_ifs with h
    · exact (h1 o s h).symm
    · exact (h2 o s h).symm
  subst e
  exact replace_block S c g ω hg

lemma VωV_apply (n : ℕ) (x y : Address n) (ω : Op (OutsideBasis n x y)) (a a' : AuxBasis n) :
    ((Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
        if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
      (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
        if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose) a a' =
      ∑ o, ∑ o', if a = outsideConfig n x y o ∧ a' = outsideConfig n x y o' then ω o o' else 0 := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, apply_ite star,
    star_one, star_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun o _ => Finset.sum_congr rfl (fun o' _ => ?_))
  by_cases h1 : a = outsideConfig n x y o
  · by_cases h2 : a' = outsideConfig n x y o'
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, one_mul, mul_one]
    · have h3 : ¬(a = outsideConfig n x y o ∧ a' = outsideConfig n x y o') := fun h => h2 h.2
      rw [if_neg h2, if_neg h3, mul_zero]
  · have h3 : ¬(a = outsideConfig n x y o ∧ a' = outsideConfig n x y o') := fun h => h1 h.1
    rw [if_neg h1, if_neg h3, zero_mul, zero_mul]


lemma portEncoding_inj (n : ℕ) : Function.Injective (portEncoding n) := by
  intro l l' h
  have hb : ∀ k : Fin (n+1), (if hk : k.val < n then l.1 ⟨k.val, hk⟩ else l.2) =
      (if hk : k.val < n then l'.1 ⟨k.val, hk⟩ else l'.2) := by
    intro k
    have := congrFun h (k, true)
    simpa [portEncoding] using this
  apply Prod.ext
  · funext i
    have := hb ⟨i.val, by omega⟩
    simpa [i.2] using this
  · have := hb ⟨n, by omega⟩
    simpa using this

lemma replace_zero {q : Type} [Fintype q] {_i : DecidableEq q} (S : Finset q) (c : q → Bool) :
    replace S c 0 = 0 := by
  ext u v; unfold replace; simp

lemma extend_block {a b r : Type} (Φ : Map a b) (hΦ : Φ 0 = 0) (r0 r0' : r) (M : Op a) :
    extend (r := r) Φ (Matrix.of fun u v => if u.1 = r0 ∧ v.1 = r0' then M u.2 v.2 else 0) =
      Matrix.of fun u v => if u.1 = r0 ∧ v.1 = r0' then Φ M u.2 v.2 else 0 := by
  ext u v
  unfold extend
  simp only [Matrix.of_apply]
  by_cases h : u.1 = r0 ∧ v.1 = r0'
  · rw [if_pos h]
    congr 2
    funext i j
    rw [if_pos h]
  · rw [if_neg h]
    have : (fun i j => if u.1 = r0 ∧ v.1 = r0' then M i j else (0:ℂ)) = (0 : Op a) := by
      funext i j; rw [if_neg h]; rfl
    rw [this, hΦ]; rfl

lemma conj_enc_block (n : ℕ) (l0 l0' : Logical n) (M : Op (AuxBasis n)) :
    conjugate (inputEncoding n)
      (Matrix.of fun (u v : Logical n × AuxBasis n) => if u.1 = l0 ∧ v.1 = l0' then M u.2 v.2 else 0) =
      Matrix.of fun (s s' : Sector n) =>
        if s.1 = portEncoding n l0 ∧ s'.1 = portEncoding n l0' then M s.2 s'.2 else 0 := by
  ext ⟨p, a⟩ ⟨p', a'⟩
  simp only [conjugate, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (l0', a')]
  · rw [Finset.sum_eq_single (l0, a)]
    · simp only [inputEncoding, encodingMatrix, true_and, if_true]
      by_cases h1 : p = portEncoding n l0 <;> by_cases h2 : p' = portEncoding n l0' <;> simp [h1, h2]
    · intro w _ hw
      simp only [inputEncoding, encodingMatrix]
      by_cases h : w.1 = l0
      · have : w.2 ≠ a := fun h' => hw (Prod.ext h h')
        simp [Ne.symm this]
      · simp [h]
    · simp
  · intro w _ hw
    by_cases h : w.1 = l0'
    · apply mul_eq_zero_of_right
      have : w.2 ≠ a' := fun h' => hw (Prod.ext h h')
      simp [inputEncoding, encodingMatrix, Ne.symm this]
    · apply mul_eq_zero_of_left
      refine Finset.sum_eq_zero (fun w' _ => ?_)
      apply mul_eq_zero_of_right
      simp [h]
  · simp

lemma decode_block (n : ℕ) (l1 l1' : Logical n) (M : Op (AuxBasis n)) :
    decode n (Matrix.of fun (s s' : Sector n) =>
        if s.1 = portEncoding n l1 ∧ s'.1 = portEncoding n l1' then M s.2 s'.2 else 0) =
      Matrix.of fun (u v : Logical n × AuxBasis n) => if u.1 = l1 ∧ v.1 = l1' then M u.2 v.2 else 0 := by
  ext ⟨l, a⟩ ⟨l', a'⟩
  unfold decode
  simp only [Matrix.of_apply]
  have e : ((portEncoding n l = portEncoding n l1 ∧ portEncoding n l' = portEncoding n l1') ↔
      (l = l1 ∧ l' = l1')) :=
    ⟨fun h => ⟨portEncoding_inj n h.1, portEncoding_inj n h.2⟩, fun h => ⟨by rw [h.1], by rw [h.2]⟩⟩
  rw [Finset.sum_eq_zero]
  · simp only [ite_self, add_zero]
    by_cases h : l = l1 ∧ l' = l1'
    · rw [if_pos (e.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (e.mp h')), if_neg h]
  · intro p _
    split_ifs with h h'
    · rfl
    · exact absurd ⟨l1, h'.1⟩ h
    · rfl


lemma EAE_block (n : ℕ) (D : Database n) (x y : Address n) (b b' : Bool)
    (ω : Op (OutsideBasis n x y)) (j : Path n) (P P' : PortBasis n)
    (gx gy : OutsideBasis n x y → AuxBasis n)
    (hx : ∀ o, pairConfig n D x y x j b o = (P, gx o))
    (hy : ∀ o, pairConfig n D x y y j b' o = (P', gy o)) :
    pairEmbedding n D x y x * Ablk n x y b b' ω j * (pairEmbedding n D x y y)ᴴ =
      Matrix.of fun (s s' : Sector n) => if s.1 = P ∧ s'.1 = P' then
        ∑ o, ∑ o', (if s.2 = gx o ∧ s'.2 = gy o' then ω o o' else 0) else 0 := by
  ext s s'
  have inner : ∀ t' : PB n x y,
      (∑ t, pairEmbedding n D x y x s t * Ablk n x y b b' ω j t t') =
        if t'.1 = (j, b') then ∑ o, pairEmbedding n D x y x s ((j, b), o) * ω o t'.2 else 0 := by
    intro t'
    rw [Fintype.sum_prod_type (α₁ := Path n × Bool) (α₂ := OutsideBasis n x y),
      Finset.sum_eq_single (j, b)]
    · by_cases h : t'.1 = (j, b')
      · rw [if_pos h]
        refine Finset.sum_congr rfl (fun o _ => ?_)
        simp [Ablk, h]
      · rw [if_neg h]
        refine Finset.sum_eq_zero (fun o _ => ?_)
        simp only [Ablk, Matrix.of_apply]
        rw [if_neg (fun h' => h h'.2), mul_zero]
    · intro t1 _ ht1
      refine Finset.sum_eq_zero (fun o _ => ?_)
      simp only [Ablk, Matrix.of_apply]
      rw [if_neg (fun h' => ht1 h'.1), mul_zero]
    · simp
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, inner, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type (α₁ := Path n × Bool) (α₂ := OutsideBasis n x y),
    Finset.sum_eq_single (j, b')]
  · simp only [if_true, Matrix.conjTranspose_apply, pairEmbedding, hx, hy, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
    obtain ⟨p, a⟩ := s
    obtain ⟨p', a'⟩ := s'
    by_cases hP : p = P ∧ p' = P'
    · rw [if_pos hP, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun o' _ => ?_)
      by_cases h2 : a' = gy o'
      · rw [if_pos (by rw [hP.2, h2])]
        refine Finset.sum_congr rfl (fun o _ => ?_)
        by_cases h1 : a = gx o
        · rw [if_pos (by rw [hP.1, h1]), if_pos ⟨h1, h2⟩]
        · rw [if_neg (fun h => h1 (Prod.mk.inj h).2), if_neg (fun h => h1 h.1)]
      · rw [if_neg (fun h => h2 (Prod.mk.inj h).2)]
        symm
        refine Finset.sum_eq_zero (fun o _ => ?_)
        rw [if_neg (fun h => h2 h.2)]
    · rw [if_neg hP]
      refine Finset.sum_eq_zero (fun o' _ => ?_)
      split_ifs with h1
      · refine Finset.sum_eq_zero (fun o _ => ?_)
        rw [if_neg]
        intro h2
        exact hP ⟨(Prod.mk.inj h2).1, (Prod.mk.inj h1).1⟩
      · rfl
  · intro t1 _ ht1
    refine Finset.sum_eq_zero (fun o _ => ?_)
    rw [if_neg ht1]
  · simp


def genAux (n : ℕ) (x y : Address n) (j : ℕ) (o : OutsideBasis n x y) : AuxBasis n :=
  fun q => if ht : (.inr (.inl q) : Qubit n) ∉ footprint n x ∪ footprint n y then o ⟨q, ht⟩
    else decide (q = starA n j)

lemma history_zero (n : ℕ) (z : Address n) (b : Bool) (D : Database n) :
    historyConfig n 0 z b D = endpoint n 0 z b D := by
  simp [historyConfig]

lemma config_gen (n : ℕ) (D : Database n) (x y z : Address n) (j : Path n) (b c : Bool)
    (hh : historyConfig n j z b D = endpoint n j z c D) (o : OutsideBasis n x y) :
    pairConfig n D x y z j b o = (portEncoding n (z, c), genAux n x y j o) := by
  unfold pairConfig
  simp only
  rw [hh]
  refine Prod.ext ?_ ?_
  · exact endpoint_ports n j z c D
  · funext q
    simp only [genAux]
    split_ifs with ht
    · exact endpoint_aux n j z c D q
    · rfl

lemma config_zero (n : ℕ) (D : Database n) (x y z : Address n) (b : Bool) (o : OutsideBasis n x y) :
    pairConfig n D x y z ⟨0, by omega⟩ b o = (portEncoding n (z, b), genAux n x y 0 o) :=
  config_gen n D x y z ⟨0, by omega⟩ b b (history_zero n z b D) o

lemma config_last (n : ℕ) (hn : 1 ≤ n) (D : Database n) (x y z : Address n) (b : Bool)
    (o : OutsideBasis n x y) :
    pairConfig n D x y z ⟨length n, by omega⟩ b o =
      (portEncoding n (z, xor b (D z)), genAux n x y (length n) o) :=
  config_gen n D x y z ⟨length n, by omega⟩ b _ (final_history n hn z b D) o

lemma starA_zero (n : ℕ) : starA n 0 = .inl ⟨⟨0, by omega⟩, (fun _ => false, 0)⟩ := rfl

lemma start_eq (n : ℕ) (q : Auxiliary n) (hq : q ∈ rootCarrier n 0) :
    startCarrier n q = decide (q = starA n 0) := by
  rcases q with ⟨⟨k, hk1⟩, v, t⟩ | w
  · simp only [rootCarrier, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hk, hv⟩ := hq
    subst hk
    subst hv
    rw [starA_zero]
    simp only [startCarrier, true_and, Sum.inl.injEq, decide_eq_decide]
    constructor
    · rintro rfl; rfl
    · intro h
      have := congrArg (fun s : Carrier n => s.2.2) h
      simpa using this
  · simp [rootCarrier] at hq

lemma outside_not_root (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (q : Auxiliary n)
    (ht : (.inr (.inl q) : Qubit n) ∉ footprint n x ∪ footprint n y) :
    q ∉ rootCarrier n 0 ∪ rootCarrier n (length n) := by
  intro hq
  apply ht
  exact Finset.mem_union_left _ (root_mem_fp n hn x q hq)

lemma cfg_root (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (o : OutsideBasis n x y) (q : Auxiliary n)
    (hq : q ∈ rootCarrier n 0 ∪ rootCarrier n (length n)) : outsideConfig n x y o q = false := by
  unfold outsideConfig
  rw [dif_neg]
  intro h
  exact outside_not_root n hn x y q h hq

lemma genAux_root (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (j : ℕ) (o : OutsideBasis n x y)
    (q : Auxiliary n) (hq : q ∈ rootCarrier n 0 ∪ rootCarrier n (length n)) :
    genAux n x y j o q = decide (q = starA n j) := by
  unfold genAux
  rw [dif_neg]
  intro h
  exact outside_not_root n hn x y q h hq

lemma cfg_root0 (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (o o' : OutsideBasis n x y) (q : Auxiliary n)
    (hq : q ∈ rootCarrier n 0) : outsideConfig n x y o q = outsideConfig n x y o' q := by
  rw [cfg_root n hn x y o q (Finset.mem_union_left _ hq),
    cfg_root n hn x y o' q (Finset.mem_union_left _ hq)]

lemma g0_eq (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (o : OutsideBasis n x y)
    {inst : DecidablePred (· ∈ rootCarrier n 0)} :
    (fun s => @ite _ (s ∈ rootCarrier n 0) (inst s) (startCarrier n s) (outsideConfig n x y o s)) =
      genAux n x y 0 o := by
  funext q
  by_cases hr : q ∈ rootCarrier n 0
  · rw [if_pos hr, start_eq n q hr, genAux_root n hn x y 0 o q (Finset.mem_union_left _ hr)]
  · rw [if_neg hr]
    unfold outsideConfig genAux
    by_cases ht : (.inr (.inl q) : Qubit n) ∉ footprint n x ∪ footprint n y
    · rw [dif_pos ht, dif_pos (by exact ht)]
    · rw [dif_neg ht, dif_neg (by exact ht)]
      symm
      rw [decide_eq_false_iff_not]
      rintro rfl
      exact hr (by
        have := starA_mem n hn 0 (Or.inl rfl)
        simp only [rootCarrier, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          starA] at this ⊢
        simp)

lemma gL_eq (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (o : OutsideBasis n x y)
    (U : Finset (Auxiliary n)) (hU : ∀ s, s ∈ U ↔ s ∈ rootCarrier n 0 ∨ s ∈ rootCarrier n (length n))
    {inst : DecidablePred (· ∈ U)} :
    (fun s => @ite _ (s ∈ U) (inst s) false (genAux n x y (length n) o s)) =
      outsideConfig n x y o := by
  funext q
  by_cases hr : q ∈ rootCarrier n 0 ∨ q ∈ rootCarrier n (length n)
  · rw [if_pos ((hU q).mpr hr), cfg_root n hn x y o q (Finset.mem_union.mpr hr)]
  · rw [if_neg (fun h => hr ((hU q).mp h))]
    have hr' : q ∉ rootCarrier n 0 ∪ rootCarrier n (length n) := fun h => hr (Finset.mem_union.mp h)
    unfold outsideConfig genAux
    by_cases ht : (.inr (.inl q) : Qubit n) ∉ footprint n x ∪ footprint n y
    · rw [dif_pos ht, dif_pos (by exact ht)]
    · rw [dif_neg ht, dif_neg (by exact ht)]
      rw [decide_eq_false_iff_not]
      rintro rfl
      exact hr' (starA_mem n hn _ (Or.inr rfl))

lemma genAux_rootU (n : ℕ) (hn : 1 ≤ n) (x y : Address n)
    (U : Finset (Auxiliary n)) (hU : ∀ s, s ∈ U ↔ s ∈ rootCarrier n 0 ∨ s ∈ rootCarrier n (length n))
    (o o' : OutsideBasis n x y) (q : Auxiliary n) (hq : q ∈ U) :
    genAux n x y (length n) o q = genAux n x y (length n) o' q := by
  rw [genAux_root n hn x y _ o q (Finset.mem_union.mpr ((hU q).mp hq)),
    genAux_root n hn x y _ o' q (Finset.mem_union.mpr ((hU q).mp hq))]

lemma g0_in (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (o : OutsideBasis n x y) (s : Auxiliary n)
    (hs : s ∈ rootCarrier n 0) : startCarrier n s = genAux n x y 0 o s := by
  have := congrFun (g0_eq n hn x y o (inst := fun s => Classical.propDecidable _)) s
  rw [if_pos hs] at this
  exact this

lemma g0_out (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (o : OutsideBasis n x y) (s : Auxiliary n)
    (hs : s ∉ rootCarrier n 0) : outsideConfig n x y o s = genAux n x y 0 o s := by
  have := congrFun (g0_eq n hn x y o (inst := fun s => Classical.propDecidable _)) s
  rw [if_neg hs] at this
  exact this

lemma gL_in (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (o : OutsideBasis n x y)
    (U : Finset (Auxiliary n)) (hU : ∀ s, s ∈ U ↔ s ∈ rootCarrier n 0 ∨ s ∈ rootCarrier n (length n))
    (s : Auxiliary n) (hs : s ∈ U) : false = outsideConfig n x y o s := by
  have := congrFun (gL_eq n hn x y o U hU (inst := fun s => Classical.propDecidable _)) s
  rw [if_pos hs] at this
  exact this

lemma gL_out (n : ℕ) (hn : 1 ≤ n) (x y : Address n) (o : OutsideBasis n x y)
    (U : Finset (Auxiliary n)) (hU : ∀ s, s ∈ U ↔ s ∈ rootCarrier n 0 ∨ s ∈ rootCarrier n (length n))
    (s : Auxiliary n) (hs : s ∉ U) : genAux n x y (length n) o s = outsideConfig n x y o s := by
  have := congrFun (gL_eq n hn x y o U hU (inst := fun s => Classical.propDecidable _)) s
  rw [if_neg hs] at this
  exact this

lemma evolve_conj (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (D : Database n) (x y : Address n)
    (t : ℝ) (A : Op (PB n x y)) :
    evolve (sectorHamiltonian n Ω Δ D) t *
        (pairEmbedding n D x y x * A * (pairEmbedding n D x y y)ᴴ) *
        (evolve (sectorHamiltonian n Ω Δ D) t)ᴴ =
      pairEmbedding n D x y x *
        (evolve (pairGenerator n Ω D x y + pairPinning n Δ x y) t * A *
          (evolve (pairGenerator n Ω D x y + pairPinning n Δ x y) t)ᴴ) *
        (pairEmbedding n D x y y)ᴴ := by
  obtain ⟨E1, -⟩ := matrix_exp_toolkit
  obtain ⟨-, hsep, -⟩ := two_address_separation n hn Ω Δ hΩ D x y
  have ex := E1 _ _ _ t (hsep x (by simp)).2.2
  have ey := E1 _ _ _ t (hsep y (by simp)).2.2
  calc evolve (sectorHamiltonian n Ω Δ D) t *
        (pairEmbedding n D x y x * A * (pairEmbedding n D x y y)ᴴ) *
        (evolve (sectorHamiltonian n Ω Δ D) t)ᴴ
      = (evolve (sectorHamiltonian n Ω Δ D) t * pairEmbedding n D x y x) * A *
        (evolve (sectorHamiltonian n Ω Δ D) t * pairEmbedding n D x y y)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
          rw [ex, ey]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

def blockG {r a : Type} (r0 r0' : r) (M : Op a) : Op (r × a) :=
  Matrix.of fun u v => if u.1 = r0 ∧ v.1 = r0' then M u.2 v.2 else 0

lemma extend_blockG {a b r : Type} (Φ : Map a b) (hΦ : Φ 0 = 0) (r0 r0' : r) (M : Op a) :
    extend (r := r) Φ (blockG r0 r0' M) = blockG r0 r0' (Φ M) := by
  unfold blockG; convert extend_block Φ hΦ r0 r0' M

lemma conj_enc_blockG (n : ℕ) (l0 l0' : Logical n) (M : Op (AuxBasis n)) :
    conjugate (inputEncoding n) (blockG l0 l0' M) =
      blockG (portEncoding n l0) (portEncoding n l0') M := by
  unfold blockG; convert conj_enc_block n l0 l0' M

lemma decode_blockG (n : ℕ) (l1 l1' : Logical n) (M : Op (AuxBasis n)) :
    decode n (blockG (portEncoding n l1) (portEncoding n l1') M) = blockG l1 l1' M := by
  unfold blockG; convert decode_block n l1 l1' M

lemma EAE_blockG (n : ℕ) (D : Database n) (x y : Address n) (b b' : Bool)
    (ω : Op (OutsideBasis n x y)) (j : Path n) (P P' : PortBasis n)
    (gx gy : OutsideBasis n x y → AuxBasis n)
    (hx : ∀ o, pairConfig n D x y x j b o = (P, gx o))
    (hy : ∀ o, pairConfig n D x y y j b' o = (P', gy o)) :
    pairEmbedding n D x y x * Ablk n x y b b' ω j * (pairEmbedding n D x y y)ᴴ =
      blockG P P' (Matrix.of fun a a' => ∑ o, ∑ o', (if a = gx o ∧ a' = gy o' then ω o o' else 0)) := by
  rw [EAE_block n D x y b b' ω j P P' gx gy hx hy]
  unfold blockG
  ext s s'
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (D : Database n) (x y : Address n) (b b' : Bool) (ω : Op (OutsideBasis n x y))
    (hω : ω * (outsideH n Ω D x y + outsideP n Δ x y) = (outsideH n Ω D x y + outsideP n Δ x y) * ω) :
    thermalQuery n Ω Δ D (Matrix.of fun (i j : Logical n × AuxBasis n) =>
        if i.1 = (x, b) ∧ j.1 = (y, b') then
          ((Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose) i.2 j.2 else 0) =
      Matrix.of fun (i j : Logical n × AuxBasis n) =>
        if i.1 = (x, xor b (D x)) ∧ j.1 = (y, xor b' (D y)) then
          ((Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose) i.2 j.2 else 0 := by
  have hω' : ω * Kout n Ω Δ D x y = Kout n Ω Δ D x y * ω := hω
  set V := (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
    if a = outsideConfig n x y o then (1:ℂ) else 0) with hVdef
  have hV : V * ω * Vᴴ = Matrix.of fun a a' => ∑ o, ∑ o',
      if a = outsideConfig n x y o ∧ a' = outsideConfig n x y o' then ω o o' else 0 := by
    ext a a'; exact VωV_apply n x y ω a a'
  have h0 : prepareCarrier n 0 = 0 := by unfold prepareCarrier; exact replace_zero _ _
  have hR : resetCarriers n 0 = 0 := by unfold resetCarriers; exact replace_zero _ _
  have A2 : prepareCarrier n (V * ω * Vᴴ) = Matrix.of fun a a' => ∑ o, ∑ o',
      if a = genAux n x y 0 o ∧ a' = genAux n x y 0 o' then ω o o' else 0 := by
    rw [hV]
    unfold prepareCarrier
    exact replace_block' (rootCarrier n 0) (startCarrier n)
      (outsideConfig n x y) (genAux n x y 0) ω (cfg_root0 n hn x y) (g0_in n hn x y) (g0_out n hn x y)
  have A4 := EAE_blockG n D x y b b' ω ⟨0, by omega⟩ _ _ _ _ (config_zero n D x y x b)
    (config_zero n D x y y b')
  have A5 := evolve_conj n hn Ω Δ hΩ D x y (Real.pi / Ω) (Ablk n x y b b' ω ⟨0, by omega⟩)
  have A6 := W_action n Ω Δ hΩ D x y b b' ω hω'
  have A7 := EAE_blockG n D x y b b' ω ⟨length n, by omega⟩ _ _ _ _ (config_last n hn D x y x b)
    (config_last n hn D x y y b')
  have A10 : resetCarriers n (Matrix.of fun a a' => ∑ o, ∑ o',
      if a = genAux n x y (length n) o ∧ a' = genAux n x y (length n) o' then ω o o' else 0) =
      V * ω * Vᴴ := by
    rw [hV]
    unfold resetCarriers
    have hU : ∀ s, s ∈ (@Union.union _ (@Finset.instUnion _ (interfacesDecidableEq _))
        (rootCarrier n 0) (rootCarrier n (length n))) ↔
        s ∈ rootCarrier n 0 ∨ s ∈ rootCarrier n (length n) :=
      fun s => @Finset.mem_union _ (interfacesDecidableEq _) _ _ _
    exact replace_block' _ _ (genAux n x y (length n)) (outsideConfig n x y) ω
      (genAux_rootU n hn x y _ hU) (gL_in n hn x y · _ hU) (gL_out n hn x y · _ hU)
  have hX : (Matrix.of fun (i j : Logical n × AuxBasis n) =>
      if i.1 = (x, b) ∧ j.1 = (y, b') then (V * ω * Vᴴ) i.2 j.2 else 0) =
      blockG (x, b) (y, b') (V * ω * Vᴴ) := by
    unfold blockG; ext u v; simp only [Matrix.of_apply]; split_ifs <;> rfl
  have hY : (Matrix.of fun (i j : Logical n × AuxBasis n) =>
      if i.1 = (x, xor b (D x)) ∧ j.1 = (y, xor b' (D y)) then (V * ω * Vᴴ) i.2 j.2 else 0) =
      blockG (x, xor b (D x)) (y, xor b' (D y)) (V * ω * Vᴴ) := by
    unfold blockG; ext u v; simp only [Matrix.of_apply]; split_ifs <;> rfl
  rw [hX, hY]
  show extend (resetCarriers n) (decode n (conjugate (evolve (sectorHamiltonian n Ω Δ D) (Real.pi / Ω))
    (conjugate (inputEncoding n) (extend (prepareCarrier n) _)))) = _
  rw [extend_blockG (prepareCarrier n) h0, A2, conj_enc_blockG, ← A4]
  show extend (resetCarriers n) (decode n (evolve (sectorHamiltonian n Ω Δ D) (Real.pi / Ω) *
    (pairEmbedding n D x y x * Ablk n x y b b' ω ⟨0, by omega⟩ * (pairEmbedding n D x y y)ᴴ) *
    (evolve (sectorHamiltonian n Ω Δ D) (Real.pi / Ω))ᴴ)) = _
  rw [A5, A6, A7, decode_blockG, extend_blockG (resetCarriers n) hR, A10]

end ScalablePassiveQRAM.Device.ThermPair
