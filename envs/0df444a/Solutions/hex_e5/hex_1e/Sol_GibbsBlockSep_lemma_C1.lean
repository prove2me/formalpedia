-- Prove2me | solution 1 for GibbsBlockSep.lemma_C1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:43:19.699658+00:00
-- url     : https://prove2.me/submissions/a4b76729-a153-4c9b-83cd-f5e5bc6506a6

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_2a.hex_ca.Def_GibbsBlockSep_Pinning

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

open GibbsBlockSep
open Classical
open ThermalMPSChain

namespace A4Pin

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

lemma siteProd_mul {N : ℕ} (A B : Fin N → M2) :
    siteProd A * siteProd B = siteProd (fun i => A i * B i) := by
  ext x y
  simp only [siteProd, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [← Finset.prod_mul_distrib]

lemma siteProd_ct {N : ℕ} (A : Fin N → M2) :
    (siteProd A)ᴴ = siteProd (fun i => (A i)ᴴ) := by
  ext x y
  simp only [siteProd, Matrix.conjTranspose_apply, star_prod]

lemma siteProd_one {N : ℕ} : siteProd (fun _ : Fin N => (1 : M2)) = 1 := by
  ext x y
  simp only [siteProd, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma siteProd_smul {N : ℕ} (a : Fin N → ℂ) (A : Fin N → M2) :
    siteProd (fun i => a i • A i) = (∏ i, a i) • siteProd A := by
  ext x y
  simp only [siteProd, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Expansion of a product of sums of single-site operators. -/
lemma siteProd_add {N : ℕ} (A B : Fin N → M2) :
    siteProd (fun i => A i + B i) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
        siteProd (fun i => if i ∈ S then A i else B i) := by
  ext x y
  simp only [siteProd, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl ?_
  intro S _
  have hite : ∀ i, (if i ∈ S then A i else B i) (x i) (y i) =
      if i ∈ S then A i (x i) (y i) else B i (x i) (y i) := by
    intro i; split_ifs <;> rfl
  simp only [hite]
  rw [Finset.prod_ite]
  congr 1
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext i; simp
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext i; simp

/-- A product of single-site operators of the form `B Bᴴ` is positive semidefinite. -/
lemma siteProd_psd {N : ℕ} (τ : Fin N → M2) (h : ∀ i, ∃ B : M2, τ i = B * Bᴴ) :
    (siteProd τ).PosSemidef := by
  choose B hB using h
  have : siteProd τ = siteProd B * (siteProd B)ᴴ := by
    rw [siteProd_ct, siteProd_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact Matrix.posSemidef_self_mul_conjTranspose _


lemma smul_one_sq (a : ℝ) (ha : 0 ≤ a) :
    ((a : ℝ) : ℂ) • (1 : M2) = (((Real.sqrt a : ℝ) : ℂ) • (1 : M2)) * (((Real.sqrt a : ℝ) : ℂ) • (1 : M2))ᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]

lemma siteProd_loewner {N : ℕ} (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (R : Fin N → M2)
    (hR : ∀ i, ∃ B : M2, R i = B * Bᴴ) :
    (siteProd (fun i => ((a i : ℝ) : ℂ) • (1 : M2) + R i) -
      ((∏ i, a i : ℝ) : ℂ) • (1 : Op N)).PosSemidef := by
  rw [siteProd_add, ← Finset.add_sum_erase _ _
    (Finset.mem_powerset.mpr (Finset.subset_univ (Finset.univ : Finset (Fin N))))]
  have huniv : siteProd (fun i => if i ∈ (Finset.univ : Finset (Fin N))
      then ((a i : ℝ) : ℂ) • (1 : M2) else R i) = ((∏ i, a i : ℝ) : ℂ) • (1 : Op N) := by
    simp only [Finset.mem_univ, if_true]
    rw [siteProd_smul, siteProd_one]
    push_cast
    rfl
  rw [huniv, add_sub_cancel_left]
  apply Matrix.posSemidef_sum
  intro S _
  apply siteProd_psd
  intro i
  by_cases hi : i ∈ S
  · rw [if_pos hi]; exact ⟨_, smul_one_sq (a i) (ha i)⟩
  · rw [if_neg hi]; exact hR i

lemma pauli_sq (j : Fin 4) : pauli j * pauli j = 1 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli_herm (j : Fin 4) : (pauli j)ᴴ = pauli j := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.conjTranspose_apply]

lemma pauli_zero : pauli 0 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]

lemma pauli_trace (j : Fin 4) (hj : j ≠ 0) : (pauli j).trace = 0 := by
  fin_cases j
  · exact absurd rfl hj
  all_goals simp [pauli, Matrix.trace, Fin.sum_univ_two]


/-- Summing a product of single-site operators over a product of choice sets. -/
lemma sum_siteProd {N : ℕ} (G : Fin N → Bool → M2) (t : Fin N → Finset Bool) :
    ∑ σ ∈ Fintype.piFinset t, siteProd (fun i => G i (σ i)) =
      siteProd (fun i => ∑ b ∈ t i, G i b) := by
  ext x y
  simp only [siteProd, Matrix.sum_apply]
  rw [Finset.prod_univ_sum]

/-- Extension of a sign pattern on the first `k` sites by `true`. -/
def extS {n k : ℕ} (σ : Fin k → Bool) : Fin n → Bool :=
  fun i => if h : i.val < k then σ ⟨i.val, h⟩ else true

/-- The choice sets: free on the first `k` sites, `true` elsewhere. -/
def tS (n k : ℕ) : Fin n → Finset Bool :=
  fun i => if i.val < k then Finset.univ else {true}

lemma sum_extS {n k : ℕ} (hk : k ≤ n) {β : Type*} [AddCommMonoid β] (Φ : (Fin n → Bool) → β) :
    ∑ σ : Fin k → Bool, Φ (extS σ) = ∑ σ' ∈ Fintype.piFinset (tS n k), Φ σ' := by
  apply Finset.sum_nbij' (fun σ => extS σ) (fun σ' j => σ' (Fin.castLE hk j))
  · intro σ _
    rw [Fintype.mem_piFinset]
    intro i
    unfold extS tS
    by_cases h : i.val < k
    · simp [h]
    · simp [h]
  · intro σ' _
    exact Finset.mem_univ _
  · intro σ _
    funext j
    simp [extS]
  · intro σ' hσ'
    rw [Fintype.mem_piFinset] at hσ'
    funext i
    unfold extS
    by_cases h : i.val < k
    · rw [dif_pos h]; rfl
    · rw [dif_neg h]
      have := hσ' i
      unfold tS at this
      rw [if_neg h, Finset.mem_singleton] at this
      exact this.symm
  · intro σ _
    rfl

lemma card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have : Finset.univ.filter (fun i : Fin n => i.val < k) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma prod_castLE {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∏ j : Fin k, f (Fin.castLE hk j) = ∏ i : Fin n, (if i.val < k then f i else 1) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have : Finset.univ.filter (fun i : Fin n => i.val < k) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [this, Finset.prod_map]
  rfl


/-- The single-site factor `(1 + s λ P_j)/2` (and `1/2` for `P_0 = 1`). -/
def Mop (j : Fin 4) (lam : ℝ) (b : Bool) : M2 :=
  (1 / 2 : ℂ) • (1 + (((if j ≠ 0 then pm b * lam else 0 : ℝ)) : ℂ) • pauli j)

/-- The projector `(1 + s P_j)/2`. -/
def Qop (j : Fin 4) (b : Bool) : M2 := (1 / 2 : ℂ) • (1 + ((pm b : ℝ) : ℂ) • pauli j)

/-- The positive part `λ (1 + s P_j)/2` (zero for `P_0`). -/
def Rop (j : Fin 4) (lam : ℝ) (b : Bool) : M2 := if j ≠ 0 then ((lam : ℝ) : ℂ) • Qop j b else 0

/-- The scalar part `(1 - λ)/2` (resp. `1/2`). -/
def aS (j : Fin 4) (lam : ℝ) : ℝ := if j ≠ 0 then (1 - lam) / 2 else 1 / 2

lemma pm_sq (b : Bool) : ((pm b : ℝ) : ℂ) * ((pm b : ℝ) : ℂ) = 1 := by
  cases b <;> simp [pm]

lemma Mop_decomp (j : Fin 4) (lam : ℝ) (b : Bool) :
    Mop j lam b = ((aS j lam : ℝ) : ℂ) • (1 : M2) + Rop j lam b := by
  unfold Mop Rop aS Qop
  by_cases hj : j ≠ 0
  · rw [if_pos hj, if_pos hj, if_pos hj]
    ext a c
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring
  · rw [if_neg hj, if_neg hj, if_neg hj]
    ext a c
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.zero_apply]
    push_cast
    ring

lemma Qop_herm (j : Fin 4) (b : Bool) : (Qop j b)ᴴ = Qop j b := by
  unfold Qop
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, pauli_herm]
  simp

lemma Qop_idem (j : Fin 4) (b : Bool) : Qop j b * Qop j b = Qop j b := by
  have hPP := pauli_sq j
  have hss := pm_sq b
  unfold Qop
  rw [smul_mul_smul_comm]
  have h2 : ((1 : M2) + ((pm b : ℝ) : ℂ) • pauli j) * (1 + ((pm b : ℝ) : ℂ) • pauli j)
      = (2 : ℂ) • (1 + ((pm b : ℝ) : ℂ) • pauli j) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, smul_mul_smul_comm, hPP, hss, one_smul, two_smul]
    abel
  rw [h2, smul_smul]
  norm_num

lemma Rop_sq (j : Fin 4) (lam : ℝ) (hlam : 0 ≤ lam) (b : Bool) :
    ∃ B : M2, Rop j lam b = B * Bᴴ := by
  unfold Rop
  by_cases hj : j ≠ 0
  · rw [if_pos hj]
    refine ⟨((Real.sqrt lam : ℝ) : ℂ) • Qop j b, ?_⟩
    rw [Matrix.conjTranspose_smul, Qop_herm, smul_mul_smul_comm, Qop_idem]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hlam]
  · rw [if_neg hj]
    exact ⟨0, by simp⟩

lemma aS_nonneg (j : Fin 4) (lam : ℝ) (hlam1 : lam < 1) : 0 ≤ aS j lam := by
  unfold aS; split_ifs <;> linarith

lemma Mop_psd (j : Fin 4) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (b : Bool) :
    (Mop j lam b).PosSemidef := by
  rw [Mop_decomp]
  apply Matrix.PosSemidef.add
  · rw [smul_one_sq _ (aS_nonneg j lam hlam1)]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · obtain ⟨B, hB⟩ := Rop_sq j lam hlam0.le b
    rw [hB]
    exact Matrix.posSemidef_self_mul_conjTranspose _

lemma Mop_trace (j : Fin 4) (lam : ℝ) (b : Bool) : (Mop j lam b).trace = 1 := by
  unfold Mop
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul]
  by_cases hj : j ≠ 0
  · rw [pauli_trace j hj]; simp
  · rw [if_neg hj]; simp

lemma sum_Mop (j : Fin 4) (lam : ℝ) : ∑ b, Mop j lam b = 1 := by
  rw [Fintype.sum_bool]
  unfold Mop pm
  by_cases hj : j ≠ 0
  · rw [if_pos hj, if_pos hj]
    ext a c
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, if_true, Bool.false_eq_true,
      if_false]
    push_cast
    ring
  · rw [if_neg hj, if_neg hj]
    ext a c
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring

lemma sum_pm_Mop (j : Fin 4) (hj : j ≠ 0) (lam : ℝ) :
    ∑ b, ((pm b : ℝ) : ℂ) • Mop j lam b = ((lam : ℝ) : ℂ) • pauli j := by
  rw [Fintype.sum_bool]
  unfold Mop pm
  rw [if_pos hj, if_pos hj]
  ext a c
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, if_true, Bool.false_eq_true,
    if_false]
  push_cast
  ring

end A4Pin

open A4Pin in
theorem solution (n k : ℕ) (hk : k < n) (c : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (p : Fin n → Fin 4) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ τ : (Fin k → Bool) → Fin n → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ σ, ∀ i : Fin n, i.val < k → IsQubitState (τ σ i)) ∧
      (∀ σ, LoewnerLE ((((1 / 2 : ℝ) ^ k * (1 - lam) ^ pauliWeightPrefix p k : ℝ) : ℂ) • (1 : Op n))
        (pinnedProd k (τ σ))) ∧
      (1 : Op n) + ((c : ℝ) : ℂ) • pauliString p =
        ∑ σ : Fin k → Bool, pinnedProd k (τ σ) *
          ((1 : Op n) + (((c * (∏ i : Fin k, if p (Fin.castLE hk.le i) ≠ 0 then pm (σ i) else 1) *
              lam ^ (-(pauliWeightPrefix p k : ℤ)) : ℝ)) : ℂ) • pauliString (tailLabels p k)) := by
  let τ : (Fin k → Bool) → Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun σ i => Mop (p i) lam (extS σ i)
  let G : Fin n → Bool → M2 := fun i b => if i.val < k then Mop (p i) lam b else 1
  have hpin : ∀ σ, pinnedProd k (τ σ) = siteProd (fun i => G i (extS σ i)) := fun σ => rfl
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro σ i _
    exact ⟨Mop_psd (p i) lam hlam0 hlam1 _, Mop_trace _ _ _⟩
  · intro σ
    let a' : Fin n → ℝ := fun i => if i.val < k then aS (p i) lam else 1
    let R' : Fin n → M2 := fun i => if i.val < k then Rop (p i) lam (extS σ i) else 0
    have hfac : (fun i => G i (extS σ i)) = (fun i => ((a' i : ℝ) : ℂ) • (1 : M2) + R' i) := by
      funext i
      simp only [G, a', R']
      split_ifs with h
      · exact Mop_decomp _ _ _
      · simp
    have hsplit : ∀ i, a' i = (if i.val < k then (1 / 2 : ℝ) else 1) *
        (if i.val < k ∧ p i ≠ 0 then 1 - lam else 1) := by
      intro i
      simp only [a', aS]
      by_cases h1 : i.val < k <;> by_cases h2 : p i ≠ 0 <;> simp [h1, h2] <;> ring
    have hprod : ∏ i, a' i = (1 / 2 : ℝ) ^ k * (1 - lam) ^ pauliWeightPrefix p k := by
      rw [Finset.prod_congr rfl (fun i _ => hsplit i), Finset.prod_mul_distrib,
        Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const_one,
        mul_one, mul_one, Finset.prod_const, Finset.prod_const, card_filter_lt hk.le]
      rfl
    have hL := siteProd_loewner a' (fun i => by
        simp only [a']; split_ifs
        · exact aS_nonneg _ _ hlam1
        · norm_num) R' (fun i => by
        simp only [R']; split_ifs
        · exact Rop_sq _ _ hlam0.le _
        · exact ⟨0, by simp⟩)
    unfold LoewnerLE
    rw [hpin, hfac, ← hprod]
    exact hL
  · -- the decomposition identity
    have hA : ∑ σ : Fin k → Bool, pinnedProd k (τ σ) = 1 := by
      simp only [hpin]
      rw [sum_extS hk.le (fun σ' => siteProd (fun i => G i (σ' i))), sum_siteProd G (tS n k)]
      rw [← siteProd_one (N := n)]
      congr 1
      funext i
      simp only [G, tS]
      by_cases h : i.val < k
      · rw [if_pos h]; simp only [h, if_true]; exact sum_Mop _ _
      · rw [if_neg h, Finset.sum_singleton, if_neg h]
    let S : Fin n → Bool → ℝ := fun i b => if i.val < k ∧ p i ≠ 0 then pm b else 1
    have hs : ∀ σ : Fin k → Bool,
        (∏ j : Fin k, if p (Fin.castLE hk.le j) ≠ 0 then pm (σ j) else 1) =
          ∏ i, S i (extS σ i) := by
      intro σ
      have h1 : ∀ j : Fin k, (if p (Fin.castLE hk.le j) ≠ 0 then pm (σ j) else 1) =
          (fun i : Fin n => if p i ≠ 0 then pm (extS σ i) else 1) (Fin.castLE hk.le j) := by
        intro j
        simp only [extS, Fin.val_castLE, j.isLt, dif_pos]
      rw [Finset.prod_congr rfl (fun j _ => h1 j),
        prod_castLE hk.le (fun i : Fin n => if p i ≠ 0 then pm (extS σ i) else 1)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [S]
      by_cases h2 : i.val < k <;> by_cases h3 : p i ≠ 0 <;> simp [h2, h3]
    let H : Fin n → M2 := fun i =>
      if i.val < k then (if p i ≠ 0 then ((lam : ℝ) : ℂ) • pauli (p i) else 1) else 1
    have hB : ∑ σ : Fin k → Bool,
        (((∏ j : Fin k, if p (Fin.castLE hk.le j) ≠ 0 then pm (σ j) else 1) : ℝ) : ℂ) •
          pinnedProd k (τ σ) = siteProd H := by
      have h1 : ∀ σ : Fin k → Bool,
          (((∏ j : Fin k, if p (Fin.castLE hk.le j) ≠ 0 then pm (σ j) else 1) : ℝ) : ℂ) •
            pinnedProd k (τ σ) =
          siteProd (fun i => ((S i (extS σ i) : ℝ) : ℂ) • G i (extS σ i)) := by
        intro σ
        rw [hs σ, siteProd_smul, hpin]
        push_cast
        rfl
      simp only [h1]
      rw [sum_extS hk.le (fun σ' => siteProd (fun i => ((S i (σ' i) : ℝ) : ℂ) • G i (σ' i))),
        sum_siteProd (fun i b => ((S i b : ℝ) : ℂ) • G i b) (tS n k)]
      congr 1
      funext i
      simp only [S, G, H, tS]
      by_cases h : i.val < k
      · rw [if_pos h, if_pos h]
        by_cases h3 : p i ≠ 0
        · rw [if_pos h3]
          simp only [h, h3, ne_eq, not_false_eq_true, and_self, if_true]
          exact sum_pm_Mop _ h3 _
        · rw [if_neg h3]
          simp only [h, h3, and_false, if_false, if_true]
          push_cast
          simp only [one_smul]
          exact sum_Mop _ _
      · rw [if_neg h, if_neg h, Finset.sum_singleton]
        simp [h]
    have hHP : siteProd H * pauliString (tailLabels p k) =
        (((lam ^ pauliWeightPrefix p k : ℝ)) : ℂ) • pauliString p := by
      have hP : ∀ q : Fin n → Fin 4, pauliString q = siteProd (fun i => pauli (q i)) :=
        fun q => rfl
      rw [hP, hP, siteProd_mul]
      have hfac : (fun i => H i * pauli (tailLabels p k i)) =
          (fun i => (((if i.val < k ∧ p i ≠ 0 then lam else 1 : ℝ)) : ℂ) • pauli (p i)) := by
        funext i
        simp only [H, tailLabels]
        by_cases h : i.val < k
        · rw [if_pos h, if_pos h, pauli_zero, Matrix.mul_one]
          by_cases h3 : p i ≠ 0
          · rw [if_pos h3, if_pos ⟨h, h3⟩]
          · rw [if_neg h3, if_neg (fun hh => h3 hh.2)]
            push Not at h3
            rw [h3, pauli_zero]
            simp
        · rw [if_neg h, if_neg h, if_neg (fun hh => h hh.1), Matrix.one_mul]
          simp
      rw [hfac, siteProd_smul]
      congr 1
      rw [← Complex.ofReal_prod]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rfl
    -- assemble
    simp only [Matrix.mul_add, Matrix.mul_one, Finset.sum_add_distrib, hA]
    congr 1
    have hterm : ∀ σ : Fin k → Bool,
        pinnedProd k (τ σ) * ((((c * (∏ i : Fin k, if p (Fin.castLE hk.le i) ≠ 0 then pm (σ i) else 1) *
            lam ^ (-(pauliWeightPrefix p k : ℤ)) : ℝ)) : ℂ) • pauliString (tailLabels p k)) =
          (((c * lam ^ (-(pauliWeightPrefix p k : ℤ)) : ℝ)) : ℂ) •
            (((((∏ j : Fin k, if p (Fin.castLE hk.le j) ≠ 0 then pm (σ j) else 1) : ℝ) : ℂ) •
              pinnedProd k (τ σ)) * pauliString (tailLabels p k)) := by
      intro σ
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.smul_sum, ← Finset.sum_mul, hB, hHP,
      smul_smul]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hlam0.ne'), mul_one]
