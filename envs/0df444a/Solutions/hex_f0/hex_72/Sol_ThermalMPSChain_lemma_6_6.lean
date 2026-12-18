-- Prove2me | solution 1 for ThermalMPSChain.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:52:52.468395+00:00
-- url     : https://prove2.me/submissions/313b8059-7d25-4dc6-8e17-c50cf0f043ce

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Theorems.hex_17.hex_9f.Thm_ThermalMPSChain_lemma_6_4
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L65Aux

/-- single-qubit Pauli product: `σ_a σ_b = pph a b • σ_{pmul a b}` -/
def pmul : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

noncomputable def pph : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]]

lemma pauli_mul (a b : Fin 4) : pauli a * pauli b = pph a b • pauli (pmul a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pmul, pph, Matrix.mul_apply, Fin.sum_univ_two]

lemma pph_norm (a b : Fin 4) : ‖pph a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pph]

lemma pmul_zero_zero : pmul 0 0 = 0 := by decide

lemma pauli_herm (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

section nq

variable {m : ℕ}

def pm (P Q : Fin m → Fin 4) : Fin m → Fin 4 := fun i => pmul (P i) (Q i)

noncomputable def ph (P Q : Fin m → Fin 4) : ℂ := ∏ i, pph (P i) (Q i)

lemma ps_mul (P Q : Fin m → Fin 4) :
    pauliString P * pauliString Q = ph P Q • pauliString (pm P Q) := by
  ext x y
  simp only [Matrix.mul_apply, pauliString, Matrix.smul_apply, smul_eq_mul, ph, pm]
  have h1 : ∀ z : Fin m → Fin 2, (∏ i, pauli (P i) (x i) (z i)) * (∏ i, pauli (Q i) (z i) (y i)) =
      ∏ i, (pauli (P i) (x i) (z i) * pauli (Q i) (z i) (y i)) :=
    fun z => (Finset.prod_mul_distrib).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun i c => pauli (P i) (x i) c * pauli (Q i) c (y i))]
  have h2 : ∀ i, ∑ c, pauli (P i) (x i) c * pauli (Q i) c (y i) =
      pph (P i) (Q i) * pauli (pmul (P i) (Q i)) (x i) (y i) := by
    intro i
    have := congrFun (congrFun (pauli_mul (P i) (Q i)) (x i)) (y i)
    rw [Matrix.mul_apply] at this
    rw [this]
    simp
  simp only [h2]
  rw [Finset.prod_mul_distrib]

lemma ps_herm (P : Fin m → Fin 4) : (pauliString P)ᴴ = pauliString P := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliString]
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  have := congrFun (congrFun (pauli_herm (P i)) (x i)) (y i)
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma ps_zero : pauliString (0 : Fin m → Fin 4) = 1 := by
  ext x y
  simp only [pauliString, Pi.zero_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    have : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
    rw [this, Matrix.one_apply_eq]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
    rw [this, Matrix.one_apply_ne hi]

lemma ph_norm (P Q : Fin m → Fin 4) : ‖ph P Q‖ = 1 := by
  unfold ph
  rw [norm_prod]
  simp [pph_norm]

lemma supp_pm {P Q : Fin m → Fin 4} {ℓ k : ℕ} (hP : PauliSupportedIn P ℓ)
    (hQ : PauliSupportedIn Q k) : PauliSupportedIn (pm P Q) (max ℓ k) := by
  intro i hi
  simp only [pm]
  rw [hP i (le_trans (le_max_left _ _) hi), hQ i (le_trans (le_max_right _ _) hi)]
  decide

lemma supp_mono {P : Fin m → Fin 4} {ℓ k : ℕ} (hP : PauliSupportedIn P ℓ) (h : ℓ ≤ k) :
    PauliSupportedIn P k := fun i hi => hP i (le_trans h hi)

lemma supp_min {P : Fin m → Fin 4} {ℓ : ℕ} (hP : PauliSupportedIn P ℓ) :
    PauliSupportedIn P (min m ℓ) := by
  intro i hi
  rcases le_total m ℓ with h | h
  · rw [min_eq_left h] at hi; exact absurd i.isLt (by omega)
  · rw [min_eq_right h] at hi; exact hP i hi

lemma supp_zero (k : ℕ) : PauliSupportedIn (0 : Fin m → Fin 4) k := fun _ _ => rfl

end nq

section rep

variable (n : ℕ) (δ : ℝ) (cond : Prop)

/-- the target shape: a nonnegative combination of pinned terms with the required bounds -/
def Rep (X : Op (n + 1)) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (s : Fin N → Fin 6) (b : Fin N → ℕ) (B : Fin N → Fin n → Fin 4)
    (cj : Fin N → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∀ j, b j ≤ n + 1) ∧ (cond → ∀ j, 1 ≤ b j) ∧
    (∀ j, ∀ i : Fin n, b j ≤ i.val + 1 → B j i = 0) ∧ (∀ j, |cj j| ≤ δ ^ ((b j : ℤ) - 1)) ∧
    X = ∑ j, (w j : ℂ) • pinFirst (s j) (1 + (cj j : ℂ) • pauliString (B j))

variable {n δ cond}

lemma rep_zero : Rep n δ cond 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
    fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩

lemma rep_add {X Y : Op (n + 1)} (hX : Rep n δ cond X) (hY : Rep n δ cond Y) :
    Rep n δ cond (X + Y) := by
  obtain ⟨N1, w1, s1, b1, B1, c1, hw1, hb1, hc1, hB1, hcj1, rfl⟩ := hX
  obtain ⟨N2, w2, s2, b2, B2, c2, hw2, hb2, hc2, hB2, hcj2, rfl⟩ := hY
  refine ⟨N1 + N2, Fin.append w1 w2, Fin.append s1 s2, Fin.append b1 b2, Fin.append B1 B2,
    Fin.append c1 c2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hw1 i
    · simpa [Fin.append_right] using hw2 i
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hb1 i
    · simpa [Fin.append_right] using hb2 i
  · intro hc j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hc1 hc i
    · simpa [Fin.append_right] using hc2 hc i
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hB1 i
    · simpa [Fin.append_right] using hB2 i
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hcj1 i
    · simpa [Fin.append_right] using hcj2 i
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

lemma rep_smul {X : Op (n + 1)} (c : ℝ) (hc : 0 ≤ c) (hX : Rep n δ cond X) :
    Rep n δ cond ((c : ℂ) • X) := by
  obtain ⟨N, w, s, b, B, cj, hw, hb, hcb, hB, hcj, rfl⟩ := hX
  refine ⟨N, fun j => c * w j, s, b, B, cj, fun j => mul_nonneg hc (hw j), hb, hcb, hB, hcj, ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  push_cast
  rfl

lemma rep_sum {ι : Type} (t : Finset ι) (X : ι → Op (n + 1)) (h : ∀ i ∈ t, Rep n δ cond (X i)) :
    Rep n δ cond (∑ i ∈ t, X i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (rep_zero (n := n) (δ := δ) (cond := cond))
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact rep_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- identity on the first qubit tensored with `B` -/
lemma pin01 (B : Op n) (x y : Config (n + 1)) :
    pinFirst 0 B x y + pinFirst 1 B x y = (if x 0 = y 0 then 1 else 0) * B (Fin.tail x) (Fin.tail y) := by
  simp only [pinFirst]
  have hx : x 0 = 0 ∨ x 0 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h <;> simp [h]
  have hy : y 0 = 0 ∨ y 0 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with h | h <;> simp [h]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy, stabVec]

lemma one_split (x y : Config (n + 1)) :
    (1 : Op (n + 1)) x y = (if x 0 = y 0 then 1 else 0) * (1 : Op n) (Fin.tail x) (Fin.tail y) := by
  simp only [Matrix.one_apply]
  by_cases h0 : x 0 = y 0
  · by_cases ht : Fin.tail x = Fin.tail y
    · have hxy : x = y := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · exact congrFun ht j
      simp [hxy]
    · have hxy : x ≠ y := fun hxy => ht (by rw [hxy])
      simp [hxy, ht]
  · have hxy : x ≠ y := fun hxy => h0 (by rw [hxy])
    simp [hxy, h0]

lemma term_rep (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) (Q : Fin (n + 1) → Fin 4) (b : ℕ)
    (hQ : PauliSupportedIn Q b) (hb : b ≤ n + 1) (hcb : cond → 1 ≤ b) (r : ℝ)
    (hr : |7 * r| ≤ δ ^ ((b : ℤ) - 1)) :
    Rep n δ cond (((1 / 7 : ℝ) : ℂ) • (1 + ((7 * r : ℝ) : ℂ) • pauliString Q)) := by
  by_cases hb0 : b = 0
  · have hQ0 : Q = 0 := funext (fun i => hQ i (by omega))
    refine ⟨2, fun _ => 1 / 7, ![0, 1], fun _ => b, fun _ => 0, fun _ => 7 * r,
      fun _ => by norm_num, fun _ => hb, fun hc _ => hcb hc, fun _ _ _ => rfl, fun _ => hr, ?_⟩
    rw [hQ0]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      ps_zero]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_add, pin01]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [one_split x y]
    ring
  · have h1 : |7 * r| ≤ 1 := by
      refine le_trans hr ?_
      have : (0 : ℤ) ≤ (b : ℤ) - 1 := by omega
      calc δ ^ ((b : ℤ) - 1) = δ ^ (((b - 1 : ℕ)) : ℤ) := by
            congr 1; push_cast [show 1 ≤ b by omega]; ring
        _ = δ ^ (b - 1) := zpow_natCast δ (b - 1)
        _ ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
    obtain ⟨sp, sm, cp, cm, -, -, -, hcp, hcm, heq⟩ := ThermalMPSChain.lemma_6_4 n (7 * r) h1 Q
    refine ⟨2, fun _ => 1 / 7, ![sp, sm], fun _ => b, fun _ => Fin.tail Q, ![cp, cm],
      fun _ => by norm_num, fun _ => hb, fun hc _ => hcb hc, ?_, ?_, ?_⟩
    · intro j i hi
      exact hQ i.succ (by simp; omega)
    · intro j
      fin_cases j
      · simp; rw [hcp]; exact hr
      · simp; rw [hcm]; exact hr
    · rw [heq, Fin.sum_univ_two, smul_add]
      simp

end rep

section expand

variable {m : ℕ}

def coefB (β : ℂ) (t : Bool) : ℂ := if t then β else 1

def strB (R : Fin m → Fin 4) (t : Bool) : Fin m → Fin 4 := if t then R else 0

lemma hfac (β : ℂ) (R : Fin m → Fin 4) :
    1 + β • pauliString R = ∑ t : Bool, coefB β t • pauliString (strB R t) := by
  rw [Fintype.sum_bool]
  simp [coefB, strB, ps_zero, add_comm]

lemma triple (a b d : ℂ) (X Y W : Fin m → Fin 4) :
    (a • pauliString X) * (b • pauliString Y) * (d • pauliString W) =
      (a * b * d * ph X Y * ph (pm X Y) W) • pauliString (pm (pm X Y) W) := by
  rw [smul_mul_smul_comm, ps_mul, smul_smul, smul_mul_smul_comm, ps_mul, smul_smul]
  congr 1
  ring

/-- the coefficient and the string of the term labelled by `t` -/
noncomputable def kap (z c z' : ℂ) (P A P' : Fin m → Fin 4) (t : Bool × Bool × Bool) : ℂ :=
  coefB z t.1 * coefB c t.2.1 * coefB z' t.2.2 * ph (strB P t.1) (strB A t.2.1) *
    ph (pm (strB P t.1) (strB A t.2.1)) (strB P' t.2.2)

def Qs (P A P' : Fin m → Fin 4) (t : Bool × Bool × Bool) : Fin m → Fin 4 :=
  pm (pm (strB P t.1) (strB A t.2.1)) (strB P' t.2.2)

lemma expand3 (z c z' : ℂ) (P A P' : Fin m → Fin 4) :
    (1 + z • pauliString P) * (1 + c • pauliString A) * (1 + z' • pauliString P') =
      ∑ t : Bool × Bool × Bool, kap z c z' P A P' t • pauliString (Qs P A P' t) := by
  rw [hfac z P, hfac c A, hfac z' P']
  simp only [Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [add_mul, mul_add, triple, kap, Qs]
  abel

lemma kap_fff (z c z' : ℂ) (P A P' : Fin m → Fin 4) :
    kap z c z' P A P' (false, false, false) = 1 := by
  simp [kap, coefB, strB, ph, pm, pph, pmul]

lemma Qs_fff (P A P' : Fin m → Fin 4) : Qs P A P' (false, false, false) = 0 := by
  funext i
  simp [Qs, strB, pm, pmul]

end expand

section core

variable {n : ℕ} {δ : ℝ}

lemma zpow_bound (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) {b e : ℕ} (hbe : b ≤ e) :
    7 * δ ^ e ≤ δ ^ ((b : ℤ) - 1) := by
  rw [zpow_sub_one₀ hδ0.ne', zpow_natCast]
  have h7 : 7 ≤ δ⁻¹ := by
    have := one_div_le_one_div_of_le hδ0 hδ1
    simpa using this
  have hpow : δ ^ e ≤ δ ^ b := pow_le_pow_of_le_one hδ0.le (by linarith) hbe
  calc 7 * δ ^ e ≤ 7 * δ ^ b := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ δ⁻¹ * δ ^ b := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = δ ^ b * δ⁻¹ := mul_comm _ _

lemma coefB_norm {β : ℂ} {k : ℕ} (hβ : ‖β‖ ≤ δ ^ k) (t : Bool) :
    ‖coefB β t‖ ≤ δ ^ (if t then k else 0) := by
  cases t <;> simp [coefB, hβ]

lemma strB_supp {m : ℕ} {R : Fin m → Fin 4} {k : ℕ} (hR : PauliSupportedIn R k) (t : Bool) :
    PauliSupportedIn (strB R t) (if t then k else 0) := by
  cases t
  · exact supp_zero 0
  · exact hR

lemma kap_norm {m : ℕ} {z c z' : ℂ} {ℓ a ℓ' : ℕ} (hz : ‖z‖ ≤ δ ^ ℓ) (hc : ‖c‖ ≤ δ ^ a)
    (hz' : ‖z'‖ ≤ δ ^ ℓ') (hδ : 0 ≤ δ) (P A P' : Fin m → Fin 4) (t : Bool × Bool × Bool) :
    ‖kap z c z' P A P' t‖ ≤
      δ ^ ((if t.1 then ℓ else 0) + (if t.2.1 then a else 0) + (if t.2.2 then ℓ' else 0)) := by
  unfold kap
  rw [norm_mul, norm_mul, norm_mul, norm_mul, ph_norm, ph_norm, mul_one, mul_one, pow_add,
    pow_add]
  have h1 := coefB_norm hz t.1
  have h2 := coefB_norm hc t.2.1
  have h3 := coefB_norm hz' t.2.2
  apply mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
    (by positivity)

lemma core (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) (ℓ ℓ' a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ n + 1)
    (P P' A : Fin (n + 1) → Fin 4) (hP : PauliSupportedIn P ℓ) (hP' : PauliSupportedIn P' ℓ')
    (hA : PauliSupportedIn A a) (z z' : ℂ) (hz : ‖z‖ ≤ δ ^ ℓ) (hz' : ‖z'‖ ≤ δ ^ ℓ') (c : ℝ)
    (hc : |c| ≤ δ ^ a) :
    Rep n δ (1 ≤ ℓ ∧ 1 ≤ ℓ') ((1 / 2 : ℂ) •
      ((1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) * (1 + z' • pauliString P')ᴴ +
        (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
          (1 + z • pauliString P)ᴴ)) := by
  have hct : ∀ (β : ℂ) (R : Fin (n + 1) → Fin 4),
      (1 + β • pauliString R)ᴴ = 1 + star β • pauliString R := by
    intro β R
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, ps_herm]
  have hY : (1 + (c : ℂ) • pauliString A)ᴴ = 1 + (c : ℂ) • pauliString A := by
    rw [hct, show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c]
  set M := (1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) *
    (1 + z' • pauliString P')ᴴ with hM
  have hM2 : (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
      (1 + z • pauliString P)ᴴ = Mᴴ := by
    rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hY, mul_assoc]
  have hLHS : (1 / 2 : ℂ) • (M + Mᴴ) = ∑ t : Bool × Bool × Bool,
      (((kap z (c : ℂ) (star z') P A P' t).re : ℝ) : ℂ) • pauliString (Qs P A P' t) := by
    rw [hM, hct z' P', expand3, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul, ps_herm]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← add_smul, smul_smul]
    congr 1
    apply Complex.ext
    · simp
      ring
    · simp
  rw [hM2, hLHS]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (false, false, false))]
  rw [kap_fff, Qs_fff, ps_zero]
  set E := (Finset.univ : Finset (Bool × Bool × Bool)).erase (false, false, false) with hEdef
  have hE : E.card = 7 := by
    rw [hEdef, Finset.card_erase_of_mem (Finset.mem_univ _)]
    rfl
  have hsum : ((((1 : ℂ).re : ℝ)) : ℂ) • (1 : Op (n + 1)) + ∑ t ∈ E,
      (((kap z (c : ℂ) (star z') P A P' t).re : ℝ) : ℂ) • pauliString (Qs P A P' t) =
      ∑ t ∈ E, (((1 / 7 : ℝ)) : ℂ) • (1 + (((7 * (kap z (c : ℂ) (star z') P A P' t).re : ℝ)) : ℂ) •
        pauliString (Qs P A P' t)) := by
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_const, hE]
    congr 1
    · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num
    · apply Finset.sum_congr rfl
      intro t _
      congr 1
      push_cast
      ring
  rw [hsum]
  apply rep_sum
  intro t ht
  have hne : t ≠ (false, false, false) := Finset.ne_of_mem_erase ht
  set e := (if t.1 then ℓ else 0) + (if t.2.1 then a else 0) + (if t.2.2 then ℓ' else 0) with he
  set mx := max (max (if t.1 then ℓ else 0) (if t.2.1 then a else 0)) (if t.2.2 then ℓ' else 0)
    with hmx
  have hsupp : PauliSupportedIn (Qs P A P' t) (min (n + 1) mx) :=
    supp_min (supp_pm (supp_pm (strB_supp hP t.1) (strB_supp hA t.2.1)) (strB_supp hP' t.2.2))
  have hle : min (n + 1) mx ≤ e := by
    have : mx ≤ e := by
      simp only [hmx, he]
      omega
    exact le_trans (min_le_right _ _) this
  apply term_rep hδ0 hδ1 (Qs P A P' t) (min (n + 1) mx) hsupp (min_le_left _ _)
  · rintro ⟨h1, h2⟩
    obtain ⟨t1, t2, t3⟩ := t
    cases t1 <;> cases t2 <;> cases t3 <;> simp_all [hmx] <;> omega
  · have hk := kap_norm hz (show ‖(c : ℂ)‖ ≤ δ ^ a by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc)
      (show ‖star z'‖ ≤ δ ^ ℓ' by rw [norm_star]; exact hz') hδ0.le P A P' t
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
    calc 7 * |(kap z (c : ℂ) (star z') P A P' t).re| ≤ 7 * δ ^ e := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact le_trans (Complex.abs_re_le_norm _) hk
      _ ≤ δ ^ (((min (n + 1) mx : ℕ)) - 1 : ℤ) := zpow_bound hδ0 hδ1 hle

end core

end L65Aux


theorem rep65 (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) (ℓ ℓ' a : ℕ)
    (ha : a ≤ n + 1)
    (P P' A : Fin (n + 1) → Fin 4) (hP : PauliSupportedIn P ℓ) (hP' : PauliSupportedIn P' ℓ')
    (hA : PauliSupportedIn A a) (z z' : ℂ) (hz : ‖z‖ ≤ δ ^ ℓ) (hz' : ‖z'‖ ≤ δ ^ ℓ') (c : ℝ)
    (hc : |c| ≤ δ ^ a) :
    L65Aux.Rep n δ (1 ≤ ℓ ∧ 1 ≤ ℓ') ((1 / 2 : ℂ) •
      ((1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) * (1 + z' • pauliString P')ᴴ +
        (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
          (1 + z • pauliString P)ᴴ)) := by
  by_cases ha0 : a = 0
  · have hA0 : A = 0 := funext (fun i => hA i (by omega))
    have hc1 : 0 ≤ 1 + c := by
      have h1 : |c| ≤ 1 := by simpa [ha0] using hc
      linarith [neg_abs_le c]
    have hcore := L65Aux.core hδ0 hδ1 ℓ ℓ' 1 le_rfl (by omega) P P' A hP hP'
      (by rw [hA0]; exact L65Aux.supp_zero 1) z z' hz hz' 0 (by simp; positivity)
    have heq : (1 / 2 : ℂ) •
        ((1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) * (1 + z' • pauliString P')ᴴ +
          (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
            (1 + z • pauliString P)ᴴ) =
        ((1 + c : ℝ) : ℂ) • ((1 / 2 : ℂ) •
        ((1 + z • pauliString P) * (1 + ((0 : ℝ) : ℂ) • pauliString A) *
            (1 + z' • pauliString P')ᴴ +
          (1 + z' • pauliString P') * (1 + ((0 : ℝ) : ℂ) • pauliString A) *
            (1 + z • pauliString P)ᴴ)) := by
      rw [hA0, L65Aux.ps_zero]
      have h1 : (1 : Op (n + 1)) + (c : ℂ) • (1 : Op (n + 1)) =
          ((1 + c : ℝ) : ℂ) • (1 : Op (n + 1)) := by
        push_cast
        rw [add_smul, one_smul]
      rw [h1]
      rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, zero_smul, add_zero, mul_one, mul_one]
      rw [mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc,
        ← smul_add, smul_comm]
    rw [heq]
    exact L65Aux.rep_smul _ hc1 hcore
  · exact L65Aux.core hδ0 hδ1 ℓ ℓ' a (by omega) ha P P' A hP hP' hA z z' hz hz' c hc

namespace L66Aux

open L65Aux

section pexp

variable {m : ℕ}

lemma pauli_kernel1 (y x a b : Fin 2) :
    ∑ σ : Fin 4, pauli σ y x * pauli σ a b = if x = a ∧ y = b then 2 else 0 := by
  fin_cases y <;> fin_cases x <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, Fin.sum_univ_succ] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

lemma pauli_row1 (σ : Fin 4) (r : Fin 2) : ∑ c : Fin 2, ‖pauli σ r c‖ = 1 := by
  fin_cases σ <;> fin_cases r <;> simp [pauli, Fin.sum_univ_two]

lemma pauli_tr1 (σ : Fin 4) (hσ : σ ≠ 0) : ∑ a : Fin 2, pauli σ a a = 0 := by
  fin_cases σ <;> simp_all [pauli, Fin.sum_univ_two]

lemma pkernel (a b x y : Config m) :
    ∑ p : Fin m → Fin 4, pauliString p y x * pauliString p a b =
      if x = a ∧ y = b then (2 : ℂ) ^ m else 0 := by
  simp only [pauliString, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i σ => pauli σ (y i) (x i) * pauli σ (a i) (b i))]
  simp only [pauli_kernel1]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  apply propext
  constructor
  · intro h; exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
  · rintro ⟨rfl, rfl⟩ i; exact ⟨rfl, rfl⟩

/-- Pauli coefficient `2^{-m} Tr(P F)` -/
noncomputable def pcoef (p : Fin m → Fin 4) (F : Op m) : ℂ :=
  (1 / 2 ^ m : ℂ) * ∑ y, ∑ x, pauliString p y x * F x y

lemma pexpand (F : Op m) : F = ∑ p, pcoef p F • pauliString p := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pcoef]
  have h1 : ∀ p : Fin m → Fin 4, (1 / 2 ^ m : ℂ) * (∑ y, ∑ x, pauliString p y x * F x y) *
      pauliString p a b = (1 / 2 ^ m : ℂ) * ∑ y, ∑ x, F x y * (pauliString p y x * pauliString p a b) := by
    intro p
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    ring
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∀ y : Config m, ∑ p : Fin m → Fin 4, ∑ x : Config m,
      F x y * (pauliString p y x * pauliString p a b) =
      ∑ x : Config m, F x y * (if x = a ∧ y = b then (2 : ℂ) ^ m else 0) := by
    intro y
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum, pkernel]
  simp only [h3]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · have h2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
      simp
      field_simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro x _
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma entry_le (Y : Op m) (x y : Config m) : ‖Y x y‖ ≤ opNorm Y := by
  unfold opNorm
  set T := Matrix.toEuclideanCLM (n := Config m) (𝕜 := ℂ) Y with hT
  set e : EuclideanSpace ℂ (Config m) := EuclideanSpace.single y 1 with he
  have h1 : ‖T e‖ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
  have hen : ‖e‖ = 1 := by rw [he, EuclideanSpace.norm_single, norm_one]
  rw [hen, mul_one] at h1
  have h2 : ‖(T e) x‖ ≤ ‖T e‖ := PiLp.norm_apply_le (T e) x
  have h3 : (T e) x = Y x y := by
    have h5 : WithLp.ofLp (T e) = Y *ᵥ WithLp.ofLp e := Matrix.ofLp_toEuclideanCLM Y e
    have h4 : (T e) x = (WithLp.ofLp (T e)) x := rfl
    rw [h4, h5]
    simp [he, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h3] at h2
  linarith

lemma prow (p : Fin m → Fin 4) (y : Config m) : ∑ x, ‖pauliString p y x‖ = 1 := by
  simp only [pauliString, norm_prod]
  rw [← Fintype.prod_sum (fun i c => ‖pauli (p i) (y i) c‖)]
  simp only [pauli_row1, Finset.prod_const_one]

lemma pcoef_bound (p : Fin m → Fin 4) (F : Op m) : ‖pcoef p F‖ ≤ opNorm F := by
  unfold pcoef
  rw [norm_mul]
  have h2 : ‖(1 / 2 ^ m : ℂ)‖ = 1 / 2 ^ m := by simp
  rw [h2]
  have hb : ‖∑ y, ∑ x, pauliString p y x * F x y‖ ≤ 2 ^ m * opNorm F := by
    calc ‖∑ y, ∑ x, pauliString p y x * F x y‖
        ≤ ∑ y, ∑ x, ‖pauliString p y x‖ * ‖F x y‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun y _ => ?_))
          refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
          simp [norm_mul]
      _ ≤ ∑ y : Config m, ∑ x : Config m, ‖pauliString p y x‖ * opNorm F := by
          apply Finset.sum_le_sum; intro y _
          apply Finset.sum_le_sum; intro x _
          exact mul_le_mul_of_nonneg_left (entry_le F x y) (norm_nonneg _)
      _ = ∑ y : Config m, opNorm F := by
          apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_mul, prow, one_mul]
      _ = 2 ^ m * opNorm F := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp
  calc 1 / 2 ^ m * ‖∑ y, ∑ x, pauliString p y x * F x y‖ ≤ 1 / 2 ^ m * (2 ^ m * opNorm F) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = opNorm F := by field_simp

lemma trace_vanish (d : Fin m → Fin 2 → Fin 2 → ℂ) (F : Op m) (S : Set (Fin m))
    (hF : IsSupportedOn F S) (i0 : Fin m) (hi0 : i0 ∉ S) (hd : ∑ a, d i0 a a = 0) :
    ∑ y, ∑ x, (∏ i, d i (y i) (x i)) * F x y = 0 := by
  obtain ⟨OS, hOS⟩ := hF
  set P : Fin m → Prop := fun i => i ∈ S with hP
  set f : Fin m → Fin 2 × Fin 2 → ℂ := fun i p =>
    d i p.1 p.2 * (if P i then 1 else (if p.2 = p.1 then 1 else 0)) with hf
  have hcoef : ∑ y, ∑ x, (∏ i, d i (y i) (x i)) * F x y = ∑ z : Fin m → Fin 2 × Fin 2,
      (∏ i, f i (z i)) * OS (fun i : ↥S => (z i).2) (fun i : ↥S => (z i).1) := by
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 2)
      (fun _ => Fin 2)) _ _ (fun _ => rfl)]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
    rw [hOS]
    simp only [hf, Finset.prod_mul_distrib]
    by_cases hz : ∀ i, i ∉ S → (z i).2 = (z i).1
    · rw [if_pos hz]
      have : ∏ i, (if P i then (1 : ℂ) else (if (z i).2 = (z i).1 then 1 else 0)) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        by_cases hi : P i
        · rw [if_pos hi]
        · rw [if_neg hi, if_pos (hz i hi)]
      rw [this, mul_one]
    · rw [if_neg hz]
      push Not at hz
      obtain ⟨i, hi, hne⟩ := hz
      have : ∏ i, (if P i then (1 : ℂ) else (if (z i).2 = (z i).1 then 1 else 0)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [if_neg hi, if_neg hne]
      rw [this, mul_zero, zero_mul]
  rw [hcoef]
  set e := Equiv.piEquivPiSubtypeProd P (fun _ : Fin m => Fin 2 × Fin 2) with he
  set G : (Fin m → Fin 2 × Fin 2) → ℂ := fun z => (∏ i, f i (z i)) *
      OS (fun i : ↥S => (z i).2) (fun i : ↥S => (z i).1) with hG
  show ∑ z, G z = 0
  rw [Fintype.sum_equiv e G (fun q => G (e.symm q)) (fun z => by simp)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro qS _
  have hfac : ∀ qSc : (i : {i // ¬ P i}) → Fin 2 × Fin 2, G (e.symm (qS, qSc)) =
      ((∏ i : {i // P i}, f i (qS i)) * OS (fun i : ↥S => (qS i).2) (fun i : ↥S => (qS i).1)) *
        ∏ i : {i // ¬ P i}, f i (qSc i) := by
    intro qSc
    simp only [hG]
    have h1 : (∏ i, f i (e.symm (qS, qSc) i)) =
        (∏ i : {i // P i}, f i (qS i)) * (∏ i : {i // ¬ P i}, f i (qSc i)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype P]
      congr 1
      · refine Finset.prod_congr (by ext x; simp) (fun i _ => ?_)
        have hi : P i.1 := i.2
        simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
      · refine Finset.prod_congr (by ext x; simp) (fun i _ => ?_)
        have hi : ¬ P i.1 := i.2
        simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
    have e1 : (fun i : ↥S => (e.symm (qS, qSc) i).2) = (fun i : ↥S => (qS i).2) := by
      funext i
      have hi : P i.1 := i.2
      simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
    have e2 : (fun i : ↥S => (e.symm (qS, qSc) i).1) = (fun i : ↥S => (qS i).1) := by
      funext i
      have hi : P i.1 := i.2
      simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
    rw [h1, e1, e2]
    ring
  simp only [hfac]
  rw [← Finset.mul_sum]
  apply mul_eq_zero_of_right
  rw [← Fintype.prod_sum (fun (i : {i // ¬ P i}) (p : Fin 2 × Fin 2) => f i p)]
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨i0, hi0⟩)
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two] at hd ⊢
  have hP0 : ¬ P i0 := hi0
  simp only [hf, if_neg hP0]
  simp
  exact hd

lemma pcoef_supp (p : Fin m → Fin 4) (F : Op m) (j : ℕ) (hF : IsSupportedOn F (prefixSet m j))
    (hp : ¬ PauliSupportedIn p j) : pcoef p F = 0 := by
  unfold PauliSupportedIn at hp
  push Not at hp
  obtain ⟨i0, hi0, hpi0⟩ := hp
  unfold pcoef
  have hnot : i0 ∉ prefixSet m j := by
    simp only [prefixSet, siteSet, Set.mem_setOf_eq]
    omega
  have := trace_vanish (fun i => pauli (p i)) F (prefixSet m j) hF i0 hnot (pauli_tr1 _ hpi0)
  simp only [pauliString]
  rw [this, mul_zero]

lemma card_supp_le (j : ℕ) :
    ((Finset.univ : Finset (Fin m → Fin 4)).filter (fun p => PauliSupportedIn p j)).card ≤ 4 ^ j := by
  have h : ((Finset.univ : Finset (Fin m → Fin 4)).filter (fun p => PauliSupportedIn p j)).card ≤
      (Finset.univ : Finset (Fin j → Fin 4)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Fin m → Fin 4 => fun i : Fin j =>
      if h : i.val < m then p ⟨i.val, h⟩ else 0)
    · intro p _; simp
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
      funext i
      by_cases hij : i.val < j
      · have := congrFun hpq ⟨i.val, hij⟩
        simp only [i.isLt, dite_true] at this
        exact this
      · rw [hp i (by omega), hq i (by omega)]
  simpa using h

end pexp

section assemble

variable {N : ℕ}

lemma opNorm_nonneg' (F : Op N) : 0 ≤ opNorm F := by unfold opNorm; exact norm_nonneg _

lemma symm_sum {ι : Type} (U : Finset ι) (w : ι → ι → ℝ) (hw : ∀ α β, w α β = w β α)
    (T : ι → ι → Op N) :
    ∑ α ∈ U, ∑ β ∈ U, ((w α β : ℝ) : ℂ) • T α β =
      ∑ α ∈ U, ∑ β ∈ U, ((w α β : ℝ) : ℂ) • ((1 / 2 : ℂ) • (T α β + T β α)) := by
  have h : ∑ α ∈ U, ∑ β ∈ U, ((w α β : ℝ) : ℂ) • T β α =
      ∑ α ∈ U, ∑ β ∈ U, ((w α β : ℝ) : ℂ) • T α β := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    rw [hw]
  have h2 : ∑ α ∈ U, ∑ β ∈ U, ((w α β : ℝ) : ℂ) • ((1 / 2 : ℂ) • (T α β + T β α)) =
      (1 / 2 : ℂ) • (∑ α ∈ U, ∑ β ∈ U, ((w α β : ℝ) : ℂ) • T α β +
        ∑ α ∈ U, ∑ β ∈ U, ((w α β : ℝ) : ℂ) • T β α) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro α _
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro β _
    rw [smul_comm, smul_add]
  rw [h2, h, ← two_smul ℂ, smul_smul]
  norm_num

lemma rep_true {n : ℕ} {δ : ℝ} {cond : Prop} {X : Op (n + 1)} (h : L65Aux.Rep n δ cond X)
    (hc : cond) : L65Aux.Rep n δ True X := by
  obtain ⟨M, w, s, b, B, cj, hw, hb, hcb, hB, hcj, heq⟩ := h
  exact ⟨M, w, s, b, B, cj, hw, hb, fun _ => hcb hc, hB, hcj, heq⟩

lemma geom (m : ℕ) : ∑ ℓ ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ ℓ = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

end assemble

end L66Aux

/-- **Lemma 6.6.** arXiv:2602.13386v2, Lemma 6.6, p. 17.

On a chain of `n + 1` qubits, let `A` be a Pauli string supported in `[a]`, `a ∈ {0, …, n+1}`,
`c ∈ [-δ^a, δ^a]` with `δ = 1/7`, and let `X` be a quasilocal perturbation of the identity with
decay `γ ≤ 1/56` (Definition 5.2; `X` is not assumed Hermitian). Then
`X(I + cA)X† = ∑_j w_j |s_j⟩⟨s_j| ⊗ (I + c_j B_j)` with `B_j, c_j, w_j, |s_j⟩` as in Lemma 6.5:
finitely many weights `w_j ≥ 0`, single-qubit stabilizer states `|s_j⟩`, `b_j ∈ {1, …, n+1}`,
Pauli strings `B_j` on qubits `2, …, n+1` supported in `[2, b_j]`, and `|c_j| ≤ δ^{b_j - 1}`. -/
theorem solution (n a : ℕ) (ha : a ≤ n + 1) (A : Fin (n + 1) → Fin 4)
    (hA : PauliSupportedIn A a) (c : ℝ) (hc : |c| ≤ (1 / 7 : ℝ) ^ a) (γ : ℝ)
    (hγ : γ ≤ 1 / 56) (X : Op (n + 1)) (hX : IsQuasilocalPerturbation γ X) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (s : Fin N → Fin 6) (b : Fin N → ℕ) (B : Fin N → Fin n → Fin 4)
      (cj : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ j, b j ∈ Finset.Icc 1 (n + 1)) ∧
      (∀ j, ∀ i : Fin n, b j ≤ i.val + 1 → B j i = 0) ∧
      (∀ j, |cj j| ≤ (1 / 7 : ℝ) ^ (b j - 1)) ∧
      X * (1 + (c : ℂ) • pauliString A) * Xᴴ =
        ∑ j, (w j : ℂ) • pinFirst (s j) (1 + (cj j : ℂ) • pauliString (B j)) := by
  obtain ⟨_, F, hF, hXF⟩ := hX
  have hγ0 : 0 ≤ γ := by
    have h1 := (hF 1 (by simp)).2
    have := le_trans (L66Aux.opNorm_nonneg' (F 1)) h1
    simpa using this
  set T := ((Finset.Icc 1 (n + 1)) ×ˢ (Finset.univ : Finset (Fin (n + 1) → Fin 4))).filter
    (fun q => PauliSupportedIn q.2 q.1) with hT
  set μ : ℕ × (Fin (n + 1) → Fin 4) → ℝ := fun q => (1 / 8 : ℝ) ^ q.1 with hμ
  set zq : ℕ × (Fin (n + 1) → Fin 4) → ℂ := fun q =>
    L66Aux.pcoef q.2 (F q.1) * (8 : ℂ) ^ q.1 with hzq
  have hμsum : ∑ q ∈ T, μ q ≤ 1 := by
    rw [hT, Finset.sum_filter, Finset.sum_product]
    calc ∑ j ∈ Finset.Icc 1 (n + 1), ∑ p : Fin (n + 1) → Fin 4,
          (if PauliSupportedIn p j then μ (j, p) else 0)
        = ∑ j ∈ Finset.Icc 1 (n + 1),
            (((Finset.univ : Finset (Fin (n + 1) → Fin 4)).filter
              (fun p => PauliSupportedIn p j)).card : ℝ) * (1 / 8 : ℝ) ^ j := by
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.sum_filter]
          simp only [hμ, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc 1 (n + 1), (4 : ℝ) ^ j * (1 / 8 : ℝ) ^ j := by
          apply Finset.sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast L66Aux.card_supp_le j
      _ = ∑ j ∈ Finset.Icc 1 (n + 1), (1 / 2 : ℝ) ^ j := by
          apply Finset.sum_congr rfl; intro j _; rw [← mul_pow]; norm_num
      _ = 1 - (1 / 2 : ℝ) ^ (n + 1) := L66Aux.geom (n + 1)
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
          linarith
  set μ0 : ℝ := 1 - ∑ q ∈ T, μ q with hμ0
  have hμ0nn : 0 ≤ μ0 := by linarith
  have hFsum : ∑ j ∈ Finset.Icc 1 (n + 1), F j =
      ∑ q ∈ T, (μ q : ℂ) • (zq q • pauliString q.2) := by
    rw [Finset.sum_congr rfl (fun j _ => L66Aux.pexpand (F j))]
    rw [← Finset.sum_product' (f := fun j p => L66Aux.pcoef p (F j) • pauliString p)]
    have h1 : ∀ q ∈ T, (μ q : ℂ) • (zq q • pauliString q.2) =
        L66Aux.pcoef q.2 (F q.1) • pauliString q.2 := by
      intro q _
      rw [smul_smul]
      congr 1
      simp only [hμ, hzq]
      push_cast
      rw [mul_comm, mul_assoc, ← mul_pow]
      norm_num
    rw [Finset.sum_congr rfl h1, hT, Finset.sum_filter_of_ne]
    intro q hq hne
    by_contra hns
    apply hne
    have hq1 : q.1 ∈ Finset.Icc 1 (n + 1) := (Finset.mem_product.mp hq).1
    rw [L66Aux.pcoef_supp q.2 (F q.1) q.1 (hF q.1 hq1).1 hns, zero_smul]
  have hXdec : X = ∑ q ∈ T, (μ q : ℂ) • (1 + zq q • pauliString q.2) +
      (μ0 : ℂ) • (1 + (0 : ℂ) • pauliString (0 : Fin (n + 1) → Fin 4)) := by
    rw [hXF, hFsum]
    simp only [smul_add, Finset.sum_add_distrib, zero_smul, add_zero]
    rw [← Finset.sum_smul]
    have h1 : (∑ q ∈ T, (μ q : ℂ)) + (μ0 : ℂ) = 1 := by
      rw [hμ0]; push_cast; ring
    rw [show ∀ (A B C : Op (n + 1)), A + B + C = (A + C) + B from fun A B C => by abel,
      ← add_smul, h1, one_smul]
  -- index by `Option`
  set U := Finset.insertNone T with hU
  set μo : Option (ℕ × (Fin (n + 1) → Fin 4)) → ℝ := fun α => α.elim μ0 μ with hμo
  set zo : Option (ℕ × (Fin (n + 1) → Fin 4)) → ℂ := fun α => α.elim 0 zq with hzo
  set po : Option (ℕ × (Fin (n + 1) → Fin 4)) → (Fin (n + 1) → Fin 4) :=
    fun α => α.elim 0 Prod.snd with hpo
  set ℓo : Option (ℕ × (Fin (n + 1) → Fin 4)) → ℕ := fun α => α.elim 1 Prod.fst with hℓo
  set G : Option (ℕ × (Fin (n + 1) → Fin 4)) → Op (n + 1) :=
    fun α => 1 + zo α • pauliString (po α) with hG
  have hXU : X = ∑ α ∈ U, (μo α : ℂ) • G α := by
    rw [hU, Finset.sum_insertNone, hXdec]
    exact add_comm _ _
  have hmemU : ∀ α ∈ U, α = none ∨ ∃ q ∈ T, α = some q := by
    intro α hα
    cases α with
    | none => exact Or.inl rfl
    | some q =>
      right
      refine ⟨q, ?_, rfl⟩
      rw [hU, Finset.mem_insertNone] at hα
      exact hα q rfl
  have hμnn : ∀ α, 0 ≤ μo α := by
    intro α
    cases α with
    | none => exact hμ0nn
    | some q => exact pow_nonneg (by norm_num) _
  have hdata : ∀ α ∈ U, 1 ≤ ℓo α ∧ PauliSupportedIn (po α) (ℓo α) ∧
      ‖zo α‖ ≤ (1 / 7 : ℝ) ^ (ℓo α) := by
    intro α hα
    rcases hmemU α hα with h | ⟨q, hq, rfl⟩
    · subst h
      refine ⟨le_rfl, fun _ _ => rfl, ?_⟩
      simp [hzo, hℓo]
    · rw [hT, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hq1, -⟩, hqs⟩ := hq
      have hj := Finset.mem_Icc.mp hq1
      refine ⟨hj.1, hqs, ?_⟩
      show ‖zq q‖ ≤ (1 / 7 : ℝ) ^ q.1
      simp only [hzq]
      rw [norm_mul, norm_pow]
      have hb := L66Aux.pcoef_bound q.2 (F q.1)
      have hn := (hF q.1 hq1).2
      have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
      rw [h8]
      calc ‖L66Aux.pcoef q.2 (F q.1)‖ * 8 ^ q.1 ≤ γ ^ q.1 * 8 ^ q.1 :=
            mul_le_mul_of_nonneg_right (le_trans hb hn) (by positivity)
        _ ≤ (1 / 56 : ℝ) ^ q.1 * 8 ^ q.1 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ0 hγ _) (by positivity)
        _ = (1 / 7 : ℝ) ^ q.1 := by rw [← mul_pow]; norm_num
  -- expand `X Y X†`
  have hXH : Xᴴ = ∑ β ∈ U, (μo β : ℂ) • (G β)ᴴ := by
    rw [hXU, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [Matrix.conjTranspose_smul, show star ((μo β : ℝ) : ℂ) = ((μo β : ℝ) : ℂ) from
      Complex.conj_ofReal _]
  have hexp : X * (1 + (c : ℂ) • pauliString A) * Xᴴ = ∑ α ∈ U, ∑ β ∈ U,
      (((μo α * μo β : ℝ)) : ℂ) • (G α * (1 + (c : ℂ) • pauliString A) * (G β)ᴴ) := by
    rw [hXH]
    conv_lhs => rw [hXU]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    push_cast
    rfl
  rw [hexp, L66Aux.symm_sum U (fun α β => μo α * μo β) (fun α β => mul_comm _ _)]
  have hrep : L65Aux.Rep n (1 / 7) True (∑ α ∈ U, ∑ β ∈ U,
      (((μo α * μo β : ℝ)) : ℂ) • ((1 / 2 : ℂ) •
        (G α * (1 + (c : ℂ) • pauliString A) * (G β)ᴴ +
          G β * (1 + (c : ℂ) • pauliString A) * (G α)ᴴ))) := by
    apply L65Aux.rep_sum
    intro α hα
    apply L65Aux.rep_sum
    intro β hβ
    apply L65Aux.rep_smul _ (mul_nonneg (hμnn α) (hμnn β))
    obtain ⟨hα1, hαs, hαz⟩ := hdata α hα
    obtain ⟨hβ1, hβs, hβz⟩ := hdata β hβ
    exact L66Aux.rep_true (rep65 n (1 / 7) (by norm_num) le_rfl (ℓo α) (ℓo β) a ha (po α) (po β) A
      hαs hβs hA (zo α) (zo β) hαz hβz c hc) ⟨hα1, hβ1⟩
  obtain ⟨M, w, s, b, B, cj, hw, hb, hcb, hB, hcj, heq⟩ := hrep
  refine ⟨M, w, s, b, B, cj, hw, fun j => Finset.mem_Icc.mpr ⟨hcb trivial j, hb j⟩, hB, ?_, heq⟩
  intro j
  have h1 : 1 ≤ b j := hcb trivial j
  have := hcj j
  rwa [show ((b j : ℤ) - 1) = ((b j - 1 : ℕ) : ℤ) by push_cast [h1]; ring, zpow_natCast] at this
