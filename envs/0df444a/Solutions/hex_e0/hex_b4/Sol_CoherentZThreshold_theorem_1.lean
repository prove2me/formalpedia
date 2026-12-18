-- Prove2me | solution 1 for CoherentZThreshold.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:55:41.205931+00:00
-- url     : https://prove2.me/submissions/b771cb1a-de6d-4093-ba6c-48141227be8e

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
import Theorems.hex_93.hex_3d.Thm_CoherentZThreshold_proposition_2
import Theorems.hex_17.hex_0d.Thm_CoherentZThreshold_eq_68
import Theorems.hex_27.hex_55.Thm_CoherentZThreshold_d_le_dZ

open Matrix Filter Topology

open CoherentZThreshold

namespace E69

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem sgn_mul (a b : ZMod 2) : sgn a * sgn b = sgn (a + b) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, h10, h11]

theorem star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  unfold sgn; split_ifs <;> simp

theorem sum_sgn {m : ℕ} (t : F2Vec m) :
    ∑ y : F2Vec m, sgn (t ⬝ᵥ y) = if t = 0 then (2 : ℂ) ^ m else 0 := by
  split_ifs with ht
  · subst ht
    simp [sgn, F2Vec]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact ht (funext hcon)
    have hti : t i = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hi
    set S := ∑ y : F2Vec m, sgn (t ⬝ᵥ y)
    have hS : S = -S := by
      have e : ∑ y : F2Vec m, sgn (t ⬝ᵥ (y + Pi.single i 1)) = S :=
        Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2) : F2Vec m)) _ _ (fun y => rfl)
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc S = ∑ y : F2Vec m, sgn (t ⬝ᵥ (y + Pi.single i 1)) := e.symm
        _ = ∑ y : F2Vec m, -sgn (t ⬝ᵥ y) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [dotProduct_add, dotProduct_single, hti, mul_one]
          rcases zmod2_cases (t ⬝ᵥ y) with h | h <;> rw [h] <;> simp [sgn, h10, h11]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    simpa using this

variable {n mX mZ k : ℕ}

theorem enc_inj (C : CSSCode n mX mZ k) (α α' : F2Vec k) (y y' : F2Vec mX)
    (h : α ᵥ* C.OX + y ᵥ* C.HX = α' ᵥ* C.OX + y' ᵥ* C.HX) : α = α' ∧ y = y' := by
  have hHO : C.HX * C.OZᵀ = 0 := by
    have := congrArg Matrix.transpose C.OZ_HX
    simpa [Matrix.transpose_mul] using this
  have key : ∀ (a : F2Vec k) (z : F2Vec mX), (a ᵥ* C.OX + z ᵥ* C.HX) ᵥ* C.OZᵀ = a := by
    intro a z
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, C.OX_OZ, Matrix.vecMul_one, hHO,
      Matrix.vecMul_zero, add_zero]
  have hα : α = α' := by
    have := congrArg (fun v => v ᵥ* C.OZᵀ) h
    simp only [key] at this
    exact this
  subst hα
  refine ⟨rfl, ?_⟩
  have hy : (y - y') ᵥ* C.HX = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr (add_left_cancel h)
  have hli := Fintype.linearIndependent_iff.mp C.HX_indep (y - y')
  have hsum : ∑ i, (y - y') i • C.HX i = 0 := by
    rw [← hy]
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
  have := hli hsum
  funext i
  have h1 := this i
  rw [Pi.sub_apply, sub_eq_zero] at h1
  exact h1

theorem ket_dot {N : ℕ} (b b' : F2Vec N) : star (ket b) ⬝ᵥ ket b' = if b = b' then 1 else 0 := by
  unfold ket
  by_cases h : b = b'
  · subst h; simp [dotProduct, Pi.single_apply]
  · rw [if_neg h]
    simp only [dotProduct, Pi.star_apply, Pi.single_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = b
    · subst hx; simp [h]
    · simp [hx]

theorem star_ket {N : ℕ} (b : F2Vec N) : star (ket b) = ket b := by
  funext x; unfold ket; simp [Pi.single_apply]

theorem ket_dot' {N : ℕ} (b b' : F2Vec N) : ket b ⬝ᵥ ket b' = if b = b' then 1 else 0 := by
  rw [← ket_dot, star_ket]

theorem c_sq (m : ℕ) : star (((Real.sqrt 2 ^ m : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 ^ m : ℝ) : ℂ)⁻¹) =
    ((2 : ℂ) ^ m)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, ← mul_pow,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

theorem sum_sgn_mul {m : ℕ} (s s' : F2Vec m) :
    ∑ y : F2Vec m, sgn (s ⬝ᵥ y) * sgn (s' ⬝ᵥ y) = if s = s' then (2 : ℂ) ^ m else 0 := by
  simp_rw [sgn_mul, ← add_dotProduct]
  rw [sum_sgn]
  have : s + s' = 0 ↔ s = s' := by
    constructor
    · intro h; funext i; have := congrFun h i; simp at this
      have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact h2 _ _ this
    · intro h; subst h; funext i; simp
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h2 _
  by_cases h : s = s'
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem ketSZ_dot (C : CSSCode n mX mZ k) (s s' : F2Vec mX) (α α' : F2Vec k) :
    star (ketSZ C s α) ⬝ᵥ ketSZ C s' α' = if s = s' ∧ α = α' then 1 else 0 := by
  unfold ketSZ
  rw [star_smul, smul_dotProduct, dotProduct_smul, star_sum]
  simp only [star_smul, star_sgn, star_ket, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
    ket_dot', smul_eq_mul]
  have e : ∀ y y' : F2Vec mX, (if α ᵥ* C.OX + y ᵥ* C.HX = α' ᵥ* C.OX + y' ᵥ* C.HX then (1 : ℂ) else 0) =
      if α = α' ∧ y = y' then 1 else 0 := by
    intro y y'
    by_cases h : α ᵥ* C.OX + y ᵥ* C.HX = α' ᵥ* C.OX + y' ᵥ* C.HX
    · rw [if_pos h, if_pos (enc_inj C α α' y y' h)]
    · rw [if_neg h, if_neg]
      rintro ⟨rfl, rfl⟩; exact h rfl
  simp_rw [e]
  have e2 : ∀ x : F2Vec mX, (∑ x1 : F2Vec mX, sgn (s ⬝ᵥ x1) * (if α = α' ∧ x1 = x then (1 : ℂ) else 0)) =
      if α = α' then sgn (s ⬝ᵥ x) else 0 := by
    intro x
    by_cases hα : α = α'
    · rw [if_pos hα, Finset.sum_eq_single x]
      · rw [if_pos ⟨hα, rfl⟩, mul_one]
      · intro x1 _ hx1; rw [if_neg (fun h => hx1 h.2), mul_zero]
      · simp
    · rw [if_neg hα]
      apply Finset.sum_eq_zero
      intro x1 _
      rw [if_neg (fun h => hα h.1), mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => by rw [e2 x])]
  by_cases hα : α = α'
  · simp only [if_pos hα]
    rw [sum_sgn_mul, ← mul_assoc, c_sq]
    by_cases hs : s' = s
    · rw [if_pos hs, if_pos ⟨hs.symm, hα⟩]; field_simp
    · rw [if_neg hs, if_neg (fun h => hs h.1.symm), mul_zero]
  · simp only [if_neg hα, mul_zero, Finset.sum_const_zero]
    rw [if_neg (fun h => hα h.2)]

theorem ketSX_dot (C : CSSCode n mX mZ k) (s s' : F2Vec mX) (q q' : F2Vec k) :
    star (ketSX C s q) ⬝ᵥ ketSX C s' q' = if s = s' ∧ q = q' then 1 else 0 := by
  unfold ketSX
  rw [star_smul, smul_dotProduct, dotProduct_smul, star_sum]
  simp only [star_smul, star_sgn, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
    ketSZ_dot, smul_eq_mul]
  have e2 : ∀ x : F2Vec k, (∑ x1 : F2Vec k, sgn (x1 ⬝ᵥ q) * (if s = s' ∧ x1 = x then (1 : ℂ) else 0)) =
      if s = s' then sgn (x ⬝ᵥ q) else 0 := by
    intro x
    by_cases hs : s = s'
    · rw [if_pos hs, Finset.sum_eq_single x]
      · rw [if_pos ⟨hs, rfl⟩, mul_one]
      · intro x1 _ hx1; rw [if_neg (fun h => hx1 h.2), mul_zero]
      · simp
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro x1 _
      rw [if_neg (fun h => hs h.1), mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => by rw [e2 x])]
  by_cases hs : s = s'
  · simp only [if_pos hs]
    have e3 : ∑ x : F2Vec k, sgn (x ⬝ᵥ q') * sgn (x ⬝ᵥ q) = if q' = q then (2 : ℂ) ^ k else 0 := by
      simp_rw [dotProduct_comm _ q', dotProduct_comm _ q]
      exact sum_sgn_mul q' q
    rw [e3, ← mul_assoc, c_sq]
    by_cases hq : q' = q
    · rw [if_pos hq, if_pos ⟨hs, hq.symm⟩]; field_simp
    · rw [if_neg hq, if_neg (fun h => hq h.2.symm), mul_zero]
  · simp only [if_neg hs, mul_zero, Finset.sum_const_zero]
    rw [if_neg (fun h => hs h.1)]

theorem Utheta_norm (θ : Fin n → ℝ) (v : F2Vec n → ℂ) :
    star (Utheta θ *ᵥ v) ⬝ᵥ (Utheta θ *ᵥ v) = star v ⬝ᵥ v := by
  unfold Utheta
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, star_mul']
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hn : ‖∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j))‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro j _
    rw [Complex.norm_exp]
    unfold sgn
    split_ifs <;> simp
  have hu : star (∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j))) *
      (∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j))) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hn]; simp
  calc star (∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j))) * star (v b) *
        ((∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j))) * v b)
      = (star (∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j))) *
          (∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j)))) * (star (v b) * v b) := by ring
    _ = star (v b) * v b := by rw [hu, one_mul]

theorem star_dot_swap {V : Type} [Fintype V] (a b : V → ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

theorem self_dot_re_nonneg {V : Type} [Fintype V] (a : V → ℂ) : 0 ≤ (star a ⬝ᵥ a).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_nonneg
  intro x _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast
  positivity

theorem bessel {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] (e : ι → V → ℂ)
    (horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0) (w : V → ℂ) :
    ∑ i, ‖star (e i) ⬝ᵥ w‖ ^ 2 ≤ (star w ⬝ᵥ w).re := by
  set c : ι → ℂ := fun i => star (e i) ⬝ᵥ w with hc
  set r : V → ℂ := w - ∑ i, c i • e i with hr
  have hcw : ∀ i, star w ⬝ᵥ e i = star (c i) := fun i => by rw [hc]; simp only; rw [star_dot_swap]
  have hdot : star r ⬝ᵥ r = star w ⬝ᵥ w - ∑ i, star (c i) * c i := by
    rw [hr]
    simp only [star_sub, star_sum, star_smul, sub_dotProduct, dotProduct_sub, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, horth, hcw]
    have e1' : ∀ x, (∑ x1, star (c x1) * (if x1 = x then (1 : ℂ) else 0)) = star (c x) := by
      intro x
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    simp only [e1', sub_self, mul_zero, Finset.sum_const_zero, sub_zero]
    rfl
  have hre := self_dot_re_nonneg r
  rw [hdot, Complex.sub_re, Complex.re_sum] at hre
  have e3 : ∀ i, (star (c i) * c i).re = ‖c i‖ ^ 2 := by
    intro i; rw [Complex.star_def, Complex.conj_mul']; norm_cast
  simp only [e3] at hre
  linarith

theorem fid_le_one (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4)
    (uhat : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (hML : IsMLDecoder C θ uhat)
    (he : IsRecoveryFor C uhat e) : entFidelity (logicalChannel C θ e) ≤ 1 := by
  rw [(proposition_2 C θ hθ).2.1 uhat e hML he]
  set w := Utheta θ *ᵥ ketSX C 0 0 with hw
  have h1 : ∀ s, (⨆ u, Qprob C θ s u) ≤ ∑ u, Qprob C θ s u := by
    intro s
    apply ciSup_le
    intro u
    exact Finset.single_le_sum (fun u _ => Complex.normSq_nonneg _) (Finset.mem_univ u)
  have horth : ∀ p q : F2Vec mX × F2Vec k, star (ketSX C p.1 p.2) ⬝ᵥ ketSX C q.1 q.2 =
      if p = q then 1 else 0 := by
    intro p q
    rw [ketSX_dot]
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg (fun hh => h (Prod.ext hh.1 hh.2)), if_neg h]
  calc ∑ s, ⨆ u, Qprob C θ s u ≤ ∑ s, ∑ u, Qprob C θ s u := Finset.sum_le_sum (fun s _ => h1 s)
    _ = ∑ p : F2Vec mX × F2Vec k, ‖star (ketSX C p.1 p.2) ⬝ᵥ w‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun u _ => ?_))
        unfold Qprob amp
        rw [Complex.normSq_eq_norm_sq]
    _ ≤ (star w ⬝ᵥ w).re := bessel (fun p : F2Vec mX × F2Vec k => ketSX C p.1 p.2) horth w
    _ = 1 := by rw [hw, Utheta_norm, ketSX_dot]; simp

end E69


open E69 in
theorem solution (n mX mZ k : ℕ → ℕ) (C : ∀ i, CSSCode (n i) (mX i) (mZ i) (k i))
    (r c : ℕ) (hr : 2 ≤ r) (hc : 1 ≤ c) (hC : ∀ i, (C i).IsQLDPC r c)
    (hn : Tendsto n atTop atTop) (k0 : ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ k0)
    (θ : ∀ i, Fin (n i) → ℝ) (hθ : ∀ i j, |θ i j| < Real.pi / 4)
    (δs : ℝ) (hδs : 0 < δs) (htan : ∀ i j, |Real.tan (2 * θ i j)| ≤ δs) (hδth : δs < deltaTh r c)
    (uhat : ∀ i, F2Vec (mX i) → F2Vec (k i)) (e : ∀ i, F2Vec (mX i) → F2Vec (n i))
    (hML : ∀ i, IsMLDecoder (C i) (θ i) (uhat i)) (he : ∀ i, IsRecoveryFor (C i) (uhat i) (e i)) :
    (∀ i, 1 - entFidelity (logicalChannel (C i) (θ i) (e i)) ≤
          ((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ) * Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).dZ : ℝ)) ∧
        ((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ) * Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).dZ : ℝ)) ≤
          ((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ) * Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).distance : ℝ))) ∧
    (Tendsto (fun i => ((C i).distance : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      Tendsto (fun i => 1 - entFidelity (logicalChannel (C i) (θ i) (e i))) atTop (𝓝 0)) := by
  set b := 1 / 2 * Real.log (deltaTh r c / δs) with hb
  have hδth_pos : 0 < deltaTh r c := hδs.trans hδth
  have hbpos : 0 < b := by
    have : 1 < deltaTh r c / δs := by rw [lt_div_iff₀ hδs]; linarith
    have := Real.log_pos this
    rw [hb]; positivity
  set A : ℝ := ((2 : ℝ) ^ k0 - 1) ^ 2 with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have part1 : ∀ i, 1 - entFidelity (logicalChannel (C i) (θ i) (e i)) ≤
        A * (n i : ℝ) * Real.exp (-b * ((C i).dZ : ℝ)) ∧
      A * (n i : ℝ) * Real.exp (-b * ((C i).dZ : ℝ)) ≤ A * (n i : ℝ) * Real.exp (-b * ((C i).distance : ℝ)) := by
    intro i
    have h68 := eq_68 (C i) r c hr hc (hC i) (hk i).1 (θ i) (hθ i) δs hδs (htan i) hδth (uhat i) (e i)
      (hML i) (he i)
    refine ⟨h68.trans ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k i := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ k i ≤ (2 : ℝ) ^ k0 := pow_le_pow_right₀ (by norm_num) (hk i).2
      have h3 : ((2 : ℝ) ^ k i - 1) ^ 2 ≤ A := by
        rw [hA]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h4 : 0 ≤ (n i : ℝ) * Real.exp (-b * ((C i).dZ : ℝ)) := by positivity
      rw [show -(1 / 2 * Real.log (deltaTh r c / δs)) = -b by rw [hb]]
      calc ((2 : ℝ) ^ k i - 1) ^ 2 * (n i : ℝ) * Real.exp (-b * ((C i).dZ : ℝ))
          = ((2 : ℝ) ^ k i - 1) ^ 2 * ((n i : ℝ) * Real.exp (-b * ((C i).dZ : ℝ))) := by ring
        _ ≤ A * ((n i : ℝ) * Real.exp (-b * ((C i).dZ : ℝ))) := mul_le_mul_of_nonneg_right h3 h4
        _ = A * (n i : ℝ) * Real.exp (-b * ((C i).dZ : ℝ)) := by ring
    · have hd := d_le_dZ (C i) (hk i).1
      have hd' : ((C i).distance : ℝ) ≤ ((C i).dZ : ℝ) := by exact_mod_cast hd
      have hexp : Real.exp (-b * ((C i).dZ : ℝ)) ≤ Real.exp (-b * ((C i).distance : ℝ)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
  refine ⟨fun i => part1 i, ?_⟩
  intro hdist
  have hlb : ∀ i, 0 ≤ 1 - entFidelity (logicalChannel (C i) (θ i) (e i)) := fun i =>
    sub_nonneg.mpr (fid_le_one (C i) (θ i) (hθ i) (uhat i) (e i) (hML i) (he i))
  have hub : ∀ i, 1 - entFidelity (logicalChannel (C i) (θ i) (e i)) ≤
      A * (n i : ℝ) * Real.exp (-b * ((C i).distance : ℝ)) := fun i => (part1 i).1.trans (part1 i).2
  -- the bound tends to zero
  have hlogn : Tendsto (fun i => Real.log (n i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hev1 : ∀ᶠ i in atTop, 2 / b ≤ ((C i).distance : ℝ) / Real.log (n i : ℝ) :=
    hdist.eventually_ge_atTop (2 / b)
  have hev2 : ∀ᶠ i in atTop, 1 ≤ Real.log (n i : ℝ) := hlogn.eventually_ge_atTop 1
  have hev3 : ∀ᶠ i in atTop, 1 ≤ n i := hn.eventually_ge_atTop 1
  have hkey : Tendsto (fun i => Real.log (n i : ℝ) - b * ((C i).distance : ℝ)) atTop atBot := by
    have hneg : Tendsto (fun i => -Real.log (n i : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hlogn
    refine tendsto_atBot_mono' atTop ?_ hneg
    filter_upwards [hev1, hev2] with i h1 h2
    have hpos : 0 < Real.log (n i : ℝ) := by linarith
    rw [le_div_iff₀ hpos] at h1
    have : 2 * Real.log (n i : ℝ) ≤ b * ((C i).distance : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hbpos.le
      rw [show b * (2 / b * Real.log (n i : ℝ)) = 2 * Real.log (n i : ℝ) by field_simp] at this
      linarith
    linarith
  have hlim : Tendsto (fun i => A * Real.exp (Real.log (n i : ℝ) - b * ((C i).distance : ℝ))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp hkey).const_mul A
    simpa using this
  have hub' : ∀ᶠ i in atTop, 1 - entFidelity (logicalChannel (C i) (θ i) (e i)) ≤
      A * Real.exp (Real.log (n i : ℝ) - b * ((C i).distance : ℝ)) := by
    filter_upwards [hev3] with i hi
    have hnpos : (0 : ℝ) < n i := by exact_mod_cast hi
    refine (hub i).trans (le_of_eq ?_)
    rw [Real.exp_sub, Real.exp_log hnpos, neg_mul, Real.exp_neg]
    field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall hlb) hub'
