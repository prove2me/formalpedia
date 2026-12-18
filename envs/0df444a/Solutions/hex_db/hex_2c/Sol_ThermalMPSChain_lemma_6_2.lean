-- Prove2me | solution 1 for ThermalMPSChain.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:23:12.27017+00:00
-- url     : https://prove2.me/submissions/1acc93d2-436f-4acd-89cc-1b97e3b89eee

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L62Aux

/-- the single-qubit stabilizer projectors, entrywise -/
noncomputable def tbl : Fin 6 → Fin 2 → Fin 2 → ℂ
  | 0 => ![![1, 0], ![0, 0]]
  | 1 => ![![0, 0], ![0, 1]]
  | 2 => ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
  | 3 => ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]]
  | 4 => ![![1 / 2, -Complex.I / 2], ![Complex.I / 2, 1 / 2]]
  | 5 => ![![1 / 2, Complex.I / 2], ![-Complex.I / 2, 1 / 2]]

lemma half : (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = 1 / 2 := by
  have : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  rw [div_mul_div_comm, one_mul, this]

lemma tbl_eq (σ : Fin 6) (a b : Fin 2) : stabVec σ a * star (stabVec σ b) = tbl σ a b := by
  have hs : star (((Real.sqrt 2 : ℝ) : ℂ)) = ((Real.sqrt 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  fin_cases σ <;> fin_cases a <;> fin_cases b <;>
    simp [stabVec, tbl, hs] <;> field_simp <;> ring_nf <;> simp only [hsq, Complex.I_sq] <;> ring_nf

/-- the dual frame `|σ⟩⟨σ| - I/3`, entrywise -/
noncomputable def dd (σ : Fin 6) (a b : Fin 2) : ℂ := tbl σ a b - (if a = b then 1 / 3 else 0)

lemma frame1 (x y a b : Fin 2) :
    ∑ σ : Fin 6, dd σ y x * tbl σ a b = if x = a ∧ y = b then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
    simp [dd, tbl, Fin.sum_univ_succ] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf

lemma dd_trace (σ : Fin 6) : ∑ a : Fin 2, dd σ a a = 1 / 3 := by
  fin_cases σ <;> simp [dd, tbl, Fin.sum_univ_succ] <;> ring_nf

lemma dd_abs (σ : Fin 6) : ∑ a : Fin 2, ∑ b : Fin 2, ‖dd σ a b‖ ≤ 4 / 3 := by
  fin_cases σ <;> simp [dd, tbl, Fin.sum_univ_succ] <;> norm_num

lemma dd_star (σ : Fin 6) (a b : Fin 2) : star (dd σ a b) = dd σ b a := by
  fin_cases σ <;> fin_cases a <;> fin_cases b <;> simp [dd, tbl] <;> ring_nf

section nq

variable {n : ℕ}

/-- the dual frame operator `⊗_i (|s_i⟩⟨s_i| - I/3)` -/
noncomputable def DD (s : Fin n → Fin 6) : Op n := fun y x => ∏ i, dd (s i) (y i) (x i)

/-- the frame coefficient `Tr(D_s X)` -/
noncomputable def coef (s : Fin n → Fin 6) (X : Op n) : ℂ := (DD s * X).trace

lemma stabProj_eq (s : Fin n → Fin 6) (a b : Config n) :
    stabProj s a b = ∏ i, tbl (s i) (a i) (b i) := by
  unfold stabProj productProj
  exact Finset.prod_congr rfl (fun i _ => tbl_eq _ _ _)

lemma kernel (a b x y : Config n) :
    ∑ s : Fin n → Fin 6, (∏ i, dd (s i) (y i) (x i)) * ∏ i, tbl (s i) (a i) (b i) =
      if x = a ∧ y = b then 1 else 0 := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i σ => dd σ (y i) (x i) * tbl σ (a i) (b i))]
  simp only [frame1]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h; exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
  · rintro ⟨rfl, rfl⟩ i; exact ⟨rfl, rfl⟩

lemma frame (X : Op n) : X = ∑ s, coef s X • stabProj s := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, coef, Matrix.trace, Matrix.diag, Matrix.mul_apply, DD,
    stabProj_eq]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ y : Config n, ∑ s : Fin n → Fin 6, ∑ x : Config n,
      (∏ i, dd (s i) (y i) (x i)) * X x y * ∏ i, tbl (s i) (a i) (b i) =
      ∑ x : Config n, X x y * (if x = a ∧ y = b then 1 else 0) := by
    intro y
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← kernel a b x y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp only [h1]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro x _
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma coef_one (s : Fin n → Fin 6) : coef s 1 = (1 / 3 : ℂ) ^ n := by
  unfold coef
  rw [Matrix.mul_one]
  simp only [Matrix.trace, Matrix.diag, DD]
  rw [← Fintype.prod_sum (fun i a => dd (s i) a a)]
  simp only [dd_trace, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma entry_le (Y : Op n) (x y : Config n) : ‖Y x y‖ ≤ opNorm Y := by
  unfold opNorm
  set T := Matrix.toEuclideanCLM (n := Config n) (𝕜 := ℂ) Y with hT
  set e : EuclideanSpace ℂ (Config n) := EuclideanSpace.single y 1 with he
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

lemma coef_supp (s : Fin n → Fin 6) (Y : Op n) (S : Finset (Fin n)) (hY : IsSupportedOn Y ↑S) :
    ‖coef s Y‖ ≤ (1 / 3 : ℝ) ^ (n - S.card) * ((4 / 3 : ℝ) ^ S.card * opNorm Y) := by
  obtain ⟨OS, hOS⟩ := hY
  set P : Fin n → Prop := fun i => i ∈ (↑S : Set (Fin n)) with hP
  -- local entries are entries of `Y`
  have hOSb : ∀ u v, ‖OS u v‖ ≤ opNorm Y := by
    intro u v
    let ext : (↥(↑S : Set (Fin n)) → Fin 2) → Config n := fun w i =>
      if h : i ∈ (↑S : Set (Fin n)) then w ⟨i, h⟩ else 0
    have h0 := hOS (ext u) (ext v)
    rw [if_pos (by
      intro i hi
      have hi' : i ∉ S := hi
      simp [ext, hi'])] at h0
    have hu : (fun i : ↥(↑S : Set (Fin n)) => ext u i) = u := by funext i; simp [ext, i.2]
    have hv : (fun i : ↥(↑S : Set (Fin n)) => ext v i) = v := by funext i; simp [ext, i.2]
    rw [hu, hv] at h0
    rw [← h0]; exact entry_le Y _ _
  -- the local factor of each site
  set f : Fin n → Fin 2 × Fin 2 → ℂ := fun i p =>
    dd (s i) p.1 p.2 * (if P i then 1 else (if p.2 = p.1 then 1 else 0)) with hf
  have hcoef : coef s Y = ∑ z : Fin n → Fin 2 × Fin 2,
      (∏ i, f i (z i)) *
        OS (fun i : ↥(↑S : Set (Fin n)) => (z i).2) (fun i : ↥(↑S : Set (Fin n)) => (z i).1) := by
    unfold coef
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, DD]
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)) _ _ (fun _ => rfl)]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
    rw [hOS]
    simp only [hf, Finset.prod_mul_distrib]
    by_cases hz : ∀ i, i ∉ (↑S : Set (Fin n)) → (z i).2 = (z i).1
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
  set e := Equiv.piEquivPiSubtypeProd P (fun _ : Fin n => Fin 2 × Fin 2) with he
  set G : (Fin n → Fin 2 × Fin 2) → ℂ := fun z => (∏ i, f i (z i)) *
      OS (fun i : ↥(↑S : Set (Fin n)) => (z i).2) (fun i : ↥(↑S : Set (Fin n)) => (z i).1) with hG
  have hsplit : ∑ z, G z = (∑ qS : (i : {i // P i}) → Fin 2 × Fin 2,
      (∏ i : {i // P i}, f i (qS i)) * OS (fun i : ↥(↑S : Set (Fin n)) => (qS i).2)
        (fun i : ↥(↑S : Set (Fin n)) => (qS i).1)) *
      (∑ qS : (i : {i // ¬ P i}) → Fin 2 × Fin 2, ∏ i : {i // ¬ P i}, f i (qS i)) := by
    rw [Fintype.sum_equiv e G (fun q => G (e.symm q)) (fun z => by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro qS _
    apply Finset.sum_congr rfl
    intro qSc _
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
    have h2 : OS (fun i : ↥(↑S : Set (Fin n)) => (e.symm (qS, qSc) i).2)
        (fun i : ↥(↑S : Set (Fin n)) => (e.symm (qS, qSc) i).1) =
        OS (fun i : ↥(↑S : Set (Fin n)) => (qS i).2) (fun i : ↥(↑S : Set (Fin n)) => (qS i).1) := by
      have e1 : (fun i : ↥(↑S : Set (Fin n)) => (e.symm (qS, qSc) i).2) =
          (fun i : ↥(↑S : Set (Fin n)) => (qS i).2) := by
        funext i
        have hi : P i.1 := i.2
        simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
      have e2 : (fun i : ↥(↑S : Set (Fin n)) => (e.symm (qS, qSc) i).1) =
          (fun i : ↥(↑S : Set (Fin n)) => (qS i).1) := by
        funext i
        have hi : P i.1 := i.2
        simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
      rw [e1, e2]
    rw [h1, h2]
    ring
  show ‖∑ z, G z‖ ≤ _
  rw [hsplit, norm_mul]
  -- the complement factor
  have hB : (∑ qS : (i : {i // ¬ P i}) → Fin 2 × Fin 2, ∏ i : {i // ¬ P i}, f i (qS i)) =
      (1 / 3 : ℂ) ^ (n - S.card) := by
    rw [← Fintype.prod_sum (fun (i : {i // ¬ P i}) (p : Fin 2 × Fin 2) => f i p)]
    have hi : ∀ i : {i // ¬ P i}, ∑ p : Fin 2 × Fin 2, f i p = 1 / 3 := by
      intro i
      simp only [hf, if_neg i.2, Fintype.sum_prod_type]
      rw [← dd_trace (s i)]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp only [hi, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    simp [hP]
  rw [hB, norm_pow]
  have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  rw [h13, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- the local factor
  calc ‖∑ qS : (i : {i // P i}) → Fin 2 × Fin 2,
        (∏ i : {i // P i}, f i (qS i)) * OS (fun i : ↥(↑S : Set (Fin n)) => (qS i).2)
          (fun i : ↥(↑S : Set (Fin n)) => (qS i).1)‖
      ≤ ∑ qS : (i : {i // P i}) → Fin 2 × Fin 2, (∏ i : {i // P i}, ‖f i (qS i)‖) * opNorm Y := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun qS _ => ?_))
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left (hOSb _ _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ = (∏ i : {i // P i}, ∑ p : Fin 2 × Fin 2, ‖f i p‖) * opNorm Y := by
        rw [← Finset.sum_mul, Fintype.prod_sum]
    _ ≤ (4 / 3 : ℝ) ^ S.card * opNorm Y := by
        have hYn : 0 ≤ opNorm Y := le_trans (norm_nonneg _) (entry_le Y 0 0)
        apply mul_le_mul_of_nonneg_right _ hYn
        have hi : ∀ i : {i // P i}, ∑ p : Fin 2 × Fin 2, ‖f i p‖ ≤ 4 / 3 := by
          intro i
          simp only [hf, if_pos i.2, mul_one, Fintype.sum_prod_type]
          exact dd_abs (s i)
        calc (∏ i : {i // P i}, ∑ p : Fin 2 × Fin 2, ‖f i p‖)
            ≤ ∏ _i : {i // P i}, (4 / 3 : ℝ) :=
              Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
                (fun i _ => hi i)
          _ = (4 / 3 : ℝ) ^ S.card := by
              rw [Finset.prod_const, Finset.card_univ]
              congr 1
              simp [hP]

lemma DD_herm (s : Fin n → Fin 6) : (DD s)ᴴ = DD s := by
  ext y x
  simp only [Matrix.conjTranspose_apply, DD]
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact dd_star _ _ _

lemma trace_herm_im {A B : Op n} (hA : Aᴴ = A) (hB : Bᴴ = B) : (A * B).trace.im = 0 := by
  have h : star ((A * B).trace) = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hB, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  simp at this
  linarith

end nq

end L62Aux

/-- **Lemma 6.2 (Local perturbations of the identity are separable).**
arXiv:2602.13386v2, Lemma 6.2, p. 15.

On `n ≥ 1` qubits, let `X = I + Y` with `Y` Hermitian, `|supp(Y)| ≤ ℓ` for an integer
`0 ≤ ℓ ≤ n` (the support is any set of sites, not necessarily an interval) and `‖Y‖ ≤ 4^{-ℓ}`.
Then `X` is a nonnegative combination of stabilizer product states.

**Formalization Note.** `|supp(Y)| ≤ ℓ` is: `Y` is supported on some set of at most `ℓ` sites
(the least support is contained in every supporting set). -/
theorem solution (n : ℕ) (hn : 1 ≤ n) (ℓ : ℕ) (hℓ : ℓ ≤ n) (Y : Op n) (hY : Y.IsHermitian)
    (hsupp : ∃ S : Finset (Fin n), S.card ≤ ℓ ∧ IsSupportedOn Y ↑S)
    (hnorm : opNorm Y ≤ (1 / 4 : ℝ) ^ ℓ) :
    InStabCone (1 + Y) := by
  obtain ⟨S, hS, hY'⟩ := hsupp
  have hSn : S.card ≤ n := by
    have := Finset.card_le_univ S
    simpa using this
  -- the frame coefficients of `I + Y`
  set w : (Fin n → Fin 6) → ℝ := fun s => (L62Aux.coef s (1 + Y)).re with hw
  have hcoef_add : ∀ s, L62Aux.coef s (1 + Y) = (1 / 3 : ℂ) ^ n + L62Aux.coef s Y := by
    intro s
    unfold L62Aux.coef
    rw [Matrix.mul_add, Matrix.trace_add]
    have := L62Aux.coef_one s
    unfold L62Aux.coef at this
    rw [this]
  have him : ∀ s, (L62Aux.coef s (1 + Y)).im = 0 := by
    intro s
    unfold L62Aux.coef
    apply L62Aux.trace_herm_im (L62Aux.DD_herm s)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hY.eq]
  have hreal : ∀ s, ((w s : ℝ) : ℂ) = L62Aux.coef s (1 + Y) := by
    intro s
    apply Complex.ext
    · simp [hw]
    · simp [hw, him s]
  refine ⟨w, fun s => ?_, ?_⟩
  · -- nonnegativity
    have hb := L62Aux.coef_supp s Y S hY'
    have hre : (L62Aux.coef s (1 + Y)).re = (1 / 3 : ℝ) ^ n + (L62Aux.coef s Y).re := by
      rw [hcoef_add, Complex.add_re]
      have h13 : ((1 / 3 : ℂ)) ^ n = (((1 / 3 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; ring
      rw [h13, Complex.ofReal_re]
    show (L62Aux.coef s (1 + Y)).re ≥ 0
    rw [hre]
    have hre_le : -(‖L62Aux.coef s Y‖) ≤ (L62Aux.coef s Y).re := by
      have := Complex.abs_re_le_norm (L62Aux.coef s Y)
      have := neg_abs_le (L62Aux.coef s Y).re
      linarith
    have hkey : (1 / 3 : ℝ) ^ (n - S.card) * ((4 / 3 : ℝ) ^ S.card * opNorm Y) ≤ (1 / 3 : ℝ) ^ n := by
      have h1 : (4 / 3 : ℝ) ^ S.card * opNorm Y ≤ (4 / 3 : ℝ) ^ S.card * (1 / 4 : ℝ) ^ S.card := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc opNorm Y ≤ (1 / 4 : ℝ) ^ ℓ := hnorm
          _ ≤ (1 / 4 : ℝ) ^ S.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hS
      have h2 : (4 / 3 : ℝ) ^ S.card * (1 / 4 : ℝ) ^ S.card = (1 / 3 : ℝ) ^ S.card := by
        rw [← mul_pow]; norm_num
      have h3 : (1 / 3 : ℝ) ^ (n - S.card) * (1 / 3 : ℝ) ^ S.card = (1 / 3 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hSn]
      calc (1 / 3 : ℝ) ^ (n - S.card) * ((4 / 3 : ℝ) ^ S.card * opNorm Y)
          ≤ (1 / 3 : ℝ) ^ (n - S.card) * ((4 / 3 : ℝ) ^ S.card * (1 / 4 : ℝ) ^ S.card) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 3 : ℝ) ^ n := by rw [h2, h3]
    linarith
  · -- the decomposition
    calc 1 + Y = ∑ s, L62Aux.coef s (1 + Y) • stabProj s := L62Aux.frame (1 + Y)
      _ = ∑ s, ((w s : ℝ) : ℂ) • stabProj s := by
          apply Finset.sum_congr rfl
          intro s _
          rw [hreal]
