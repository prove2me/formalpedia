-- Prove2me | solution 1 for QaryBPQM.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:36:36.925437+00:00
-- url     : https://prove2.me/submissions/ed79827b-c23c-464d-9cd3-850669d5df44

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries
import Theorems.hex_c4.hex_1f.Thm_QaryBPQM_lemma_7

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L22

section general

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The rank-one matrix `|u⟩⟨v|`. -/
noncomputable def kb (u v : EuclideanSpace ℂ n) : Matrix n n ℂ := fun i j => u i * conj (v j)

lemma kb_mul_kb (u v w z : EuclideanSpace ℂ n) : kb u v * kb w z = ⟪v, w⟫_ℂ • kb u z := by
  ext i j
  simp only [kb, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma kb_psd (u : EuclideanSpace ℂ n) : (kb u u).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp u)
  convert this using 1
  ext i j
  simp [kb, Matrix.vecMulVec_apply]

lemma trace_kb (u : EuclideanSpace ℂ n) : (kb u u).trace = ⟪u, u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, kb, PiLp.inner_apply, RCLike.inner_apply]

variable {X : Type} [Fintype X] [DecidableEq X]

lemma blk_mul (A B C D : X → EuclideanSpace ℂ n) (a b : X → ℂ)
    (h : ∀ x y, x ≠ y → ⟪B x, C y⟫_ℂ = 0) :
    (∑ x, a x • kb (A x) (B x)) * (∑ y, b y • kb (C y) (D y)) =
      ∑ x, (a x * b x * ⟪B x, C x⟫_ℂ) • kb (A x) (D x) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single x]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kb_mul_kb, smul_smul]
  · intro y _ hyx
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, kb_mul_kb, h x y (Ne.symm hyx), zero_smul,
      smul_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx


lemma og_nonneg (V : X → EuclideanSpace ℂ n) (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) :
    0 ≤ ∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x) := by
  apply Finset.sum_nonneg
  intro x _
  rw [Matrix.nonneg_iff_posSemidef]
  exact (kb_psd (V x)).smul (by exact_mod_cast hc x)

lemma kb_zero_left (v : EuclideanSpace ℂ n) : kb (0 : EuclideanSpace ℂ n) v = 0 := by
  ext i j
  simp [kb]

lemma og_sqrt (V : X → EuclideanSpace ℂ n) (hV : ∀ x y, x ≠ y → ⟪V x, V y⟫_ℂ = 0)
    (d : X → ℝ) (hd : ∀ x, 0 ≤ d x) :
    CFC.sqrt (∑ x, ((d x : ℝ) : ℂ) • kb (V x) (V x)) =
      ∑ x, ((Real.sqrt (d x) / ‖V x‖ : ℝ) : ℂ) • kb (V x) (V x) := by
  rw [CFC.sqrt_eq_iff _ _ (og_nonneg V d hd)
    (og_nonneg V _ (fun x => div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
  rw [blk_mul V V V V _ _ hV]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h0 : V x = 0
  · rw [h0, kb_zero_left, smul_zero, smul_zero]
  · have hn : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    congr 1
    rw [inner_self_eq_norm_sq_to_K]
    have e : ((Real.sqrt (d x) / ‖V x‖ : ℝ) : ℂ) * ((Real.sqrt (d x) / ‖V x‖ : ℝ) : ℂ) *
        ((‖V x‖ : ℝ) : ℂ) ^ 2 = (((Real.sqrt (d x) * Real.sqrt (d x)) / (‖V x‖ ^ 2) * ‖V x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    erw [e]
    rw [Real.mul_self_sqrt (hd x), div_mul_cancel₀ _ (pow_ne_zero 2 hn)]

lemma og_trace (V : X → EuclideanSpace ℂ n) (c : X → ℝ) :
    (∑ x, ((c x : ℝ) : ℂ) • kb (V x) (V x)).trace.re = ∑ x, c x * ‖V x‖ ^ 2 := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_kb, inner_self_eq_norm_sq_to_K, smul_eq_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have e : ((c x : ℝ) : ℂ) * ((‖V x‖ : ℝ) : ℂ) ^ 2 = ((c x * ‖V x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  erw [e]
  exact Complex.ofReal_re _

/-- Root fidelity of two "orthogonally decomposed" states. -/
lemma og_rootFid (V W : X → EuclideanSpace ℂ n) (hV : ∀ x y, x ≠ y → ⟪V x, V y⟫_ℂ = 0)
    (hVW : ∀ x y, x ≠ y → ⟪V x, W y⟫_ℂ = 0) :
    rootFid (∑ x, kb (V x) (V x)) (∑ x, kb (W x) (W x)) = ∑ x, ‖⟪V x, W x⟫_ℂ‖ := by
  have h1 : ∀ (U : X → EuclideanSpace ℂ n), ∑ x, kb (U x) (U x) =
      ∑ x, (((1 : ℝ) : ℝ) : ℂ) • kb (U x) (U x) := by
    intro U
    simp
  unfold rootFid
  rw [h1 V, h1 W, og_sqrt V hV _ (fun x => zero_le_one)]
  rw [blk_mul V V W W _ _ (fun x y hxy => hVW x y hxy)]
  rw [blk_mul V W V V _ _ (fun x y hxy => by
    rw [← inner_conj_symm, hVW y x (Ne.symm hxy), map_zero])]
  have hcoef : ∀ x, ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * (((1 : ℝ) : ℝ) : ℂ) * ⟪V x, W x⟫_ℂ *
      ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * ⟪W x, V x⟫_ℂ =
      (((‖⟪V x, W x⟫_ℂ‖ / ‖V x‖) ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [← inner_conj_symm (W x) (V x)]
    have e : ⟪V x, W x⟫_ℂ * conj ⟪V x, W x⟫_ℂ = ((‖⟪V x, W x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * (((1 : ℝ) : ℝ) : ℂ) * ⟪V x, W x⟫_ℂ *
          ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * conj ⟪V x, W x⟫_ℂ
        = ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) * ((Real.sqrt 1 / ‖V x‖ : ℝ) : ℂ) *
            (⟪V x, W x⟫_ℂ * conj ⟪V x, W x⟫_ℂ) := by push_cast; ring
      _ = (((‖⟪V x, W x⟫_ℂ‖ / ‖V x‖) ^ 2 : ℝ) : ℂ) := by
        rw [e, Real.sqrt_one]
        push_cast
        ring
  simp_rw [hcoef]
  rw [og_sqrt V hV _ (fun x => sq_nonneg _), og_trace]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases h0 : V x = 0
  · rw [h0]
    simp
  · have hn : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp

lemma kb_sum {K L : Type} [Fintype K] [Fintype L]
    (a : K → ℂ) (x : K → EuclideanSpace ℂ n) (b : L → ℂ) (y : L → EuclideanSpace ℂ n) :
    kb (∑ k, a k • x k) (∑ k, b k • y k) = ∑ k, ∑ k', (a k * conj (b k')) • kb (x k) (y k') := by
  ext i j
  simp only [kb, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul, Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
  ring

lemma pureDM_eq_kb (a : EuclideanSpace ℂ n) : pureDM a = kb a a := rfl

lemma rootFid_pure (a b : EuclideanSpace ℂ n) : rootFid (pureDM a) (pureDM b) = ‖⟪a, b⟫_ℂ‖ := by
  have h := og_rootFid (X := Unit) (fun _ => a) (fun _ => b) (fun x y h => absurd (Subsingleton.elim x y) h)
    (fun x y h => absurd (Subsingleton.elim x y) h)
  simp only [Fintype.sum_unique] at h
  exact h

end general

section fid

variable {q : ℕ} [NeZero q]

lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma rou_conj (q : ℕ) [NeZero q] (a : ZMod q) : conj (rou q a) = rou q (-a) := by
  have h1 : rou q a * rou q (-a) = 1 := by rw [← rou_add, add_neg_cancel, rou_zero]
  have hn : ‖rou q a‖ = 1 := by
    rw [rou, show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)
      = ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : rou q a * conj (rou q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : rou q a ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)



lemma chanFid_shift {n : Type} [Fintype n] [DecidableEq n] (W : ZMod q → Matrix n n ℂ)
    (K : ZMod q → ℝ) (h : ∀ u u', rootFid (W u) (W u') = K (u' - u)) :
    chanFid W = (1 / ((q : ℝ) - 1)) * ∑ d ∈ univ.erase (0 : ZMod q), K d := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold chanFid
  simp_rw [h]
  have hin : ∀ u : ZMod q, ∑ u' ∈ univ.erase u, K (u' - u) = ∑ d ∈ univ.erase (0 : ZMod q), K d := by
    intro u
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
      sub_self]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight u) _ _ (fun _ => rfl)
  simp_rw [hin]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

lemma inner_tensor {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (a c : EuclideanSpace ℂ ι₁)
    (b d : EuclideanSpace ℂ ι₂) :
    ⟪tensorVec a b, tensorVec c d⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ := by
  simp only [PiLp.inner_apply, tensorVec, PiLp.toLp_apply, RCLike.inner_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma kron_pureDM {ι₁ ι₂ : Type} (a : EuclideanSpace ℂ ι₁) (b : EuclideanSpace ℂ ι₂) :
    pureDM a ⊗ₖ pureDM b = pureDM (tensorVec a b) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [pureDM, tensorVec, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    PiLp.toLp_apply, map_mul]
  ring

lemma fid_pure {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) :
    chanFid (pureChan ψ) = (1 / ((q : ℝ) - 1)) * ∑ d ∈ univ.erase (0 : ZMod q), ‖gram ψ 0 d‖ := by
  apply chanFid_shift
  intro u u'
  simp only [pureChan]
  rw [rootFid_pure]
  have h := hψ.2 u u'
  exact congrArg norm h

lemma norm_rou (a : ZMod q) : ‖rou q a‖ = 1 := by
  have h : rou q a * conj (rou q a) = 1 := by
    rw [rou_conj, ← rou_add, add_neg_cancel, rou_zero]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖rou q a‖ ^ 2 = 1 := by exact_mod_cast h
  have h3 : 0 ≤ ‖rou q a‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖rou q a‖ - 1), sq_nonneg (‖rou q a‖ + 1)]

section comb

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)

lemma fid_bit (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) :
    chanFid (bitComb (pureChan ψ₁) (pureChan ψ₂)) = (1 / ((q : ℝ) - 1)) *
      ∑ d ∈ univ.erase (0 : ZMod q), ‖gram ψ₁ 0 d‖ * ‖gram ψ₂ 0 d‖ := by
  apply chanFid_shift
  intro u u'
  simp only [bitComb, pureChan, kron_pureDM]
  rw [rootFid_pure, inner_tensor, norm_mul]
  rw [show ⟪ψ₁ u, ψ₁ u'⟫_ℂ = gram ψ₁ 0 (u' - u) from hψ₁.2 u u',
    show ⟪ψ₂ u, ψ₂ u'⟫_ℂ = gram ψ₂ 0 (u' - u) from hψ₂.2 u u']

/-- The Fourier components of the check-node output. -/
noncomputable def Xc (m l : ZMod q) : EuclideanSpace ℂ (ι₁ × ι₂) :=
  ∑ u, (1 / (q : ℂ) * rou q (u * m)) • tensorVec (ψ₁ u) (ψ₂ (u - l))

lemma check_decomp (l : ZMod q) :
    checkComb (pureChan ψ₁) (pureChan ψ₂) l = ∑ m, kb (Xc ψ₁ ψ₂ m l) (Xc ψ₁ ψ₂ m l) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold Xc
  simp_rw [kb_sum]
  have hc : ∀ m u u' : ZMod q, (1 / (q : ℂ) * rou q (u * m)) * conj (1 / (q : ℂ) * rou q (u' * m)) =
      (1 / (q : ℂ)) ^ 2 * rou q ((u - u') * m) := by
    intro m u u'
    rw [map_mul, rou_conj, map_div₀, map_one, Complex.conj_natCast]
    rw [show (1 / (q : ℂ)) * rou q (u * m) * (1 / q * rou q (-(u' * m))) =
      (1 / (q : ℂ)) ^ 2 * (rou q (u * m) * rou q (-(u' * m))) by ring]
    rw [← rou_add]
    congr 2
    ring
  simp_rw [hc]
  rw [Finset.sum_comm]
  simp only [checkComb, pureChan, kron_pureDM]
  simp only [pureDM_eq_kb]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hs : ∀ u' : ZMod q, ∑ m : ZMod q, rou q ((u - u') * m) = if u - u' = 0 then (q : ℂ) else 0 :=
    fun u' => sum_rou q (u - u')
  simp_rw [hs]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    congr 1
    field_simp
  · intro b _ hb
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hb)), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma check_inner (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m m' l l' : ZMod q) :
    ⟪Xc ψ₁ ψ₂ m l, Xc ψ₁ ψ₂ m' l'⟫_ℂ = if m = m' then (1 / (q : ℂ)) *
      ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l)) * rou q (a * m) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold Xc
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_tensor]
  have hg1 : ∀ a b, ⟪ψ₁ a, ψ₁ b⟫_ℂ = gram ψ₁ 0 (b - a) := fun a b => hψ₁.2 a b
  have hg2 : ∀ a b, ⟪ψ₂ a, ψ₂ b⟫_ℂ = gram ψ₂ 0 (b - a) := fun a b => hψ₂.2 a b
  simp_rw [hg1, hg2]
  have hre : ∀ u : ZMod q, ∑ u', conj (1 / (q : ℂ) * rou q (u * m)) *
      (1 / q * rou q (u' * m') * (gram ψ₁ 0 (u' - u) * gram ψ₂ 0 (u' - l' - (u - l)))) =
      (1 / (q : ℂ)) ^ 2 * rou q ((m' - m) * u) *
        ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l)) * rou q (a * m') := by
    intro u
    rw [(Fintype.sum_equiv (Equiv.addLeft u) (fun a => conj (1 / (q : ℂ) * rou q (u * m)) *
      (1 / q * rou q ((u + a) * m') * (gram ψ₁ 0 ((u + a) - u) *
        gram ψ₂ 0 ((u + a) - l' - (u - l))))) _ (fun a => rfl)).symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_mul, rou_conj, map_div₀, map_one, Complex.conj_natCast]
    rw [show u + a - u = a by ring, show u + a - l' - (u - l) = a - (l' - l) by ring]
    have e : rou q (-(u * m)) * rou q ((u + a) * m') = rou q ((m' - m) * u) * rou q (a * m') := by
      rw [← rou_add, ← rou_add]
      congr 1
      ring
    calc 1 / (q : ℂ) * rou q (-(u * m)) *
          (1 / q * rou q ((u + a) * m') * (gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l))))
        = (1 / (q : ℂ)) ^ 2 * (rou q (-(u * m)) * rou q ((u + a) * m')) *
            (gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l))) := by ring
      _ = _ := by rw [e]; ring
  simp_rw [hre]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_rou]
  by_cases hmm : m = m'
  · subst hmm
    rw [sub_self, if_pos rfl, if_pos rfl]
    field_simp
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm hmm)), if_neg hmm]
    ring

lemma fid_check (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) :
    chanFid (checkComb (pureChan ψ₁) (pureChan ψ₂)) = (1 / ((q : ℝ) - 1)) *
      ∑ d ∈ univ.erase (0 : ZMod q), ∑ m, ‖(1 / (q : ℂ)) *
        ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ := by
  apply chanFid_shift
  intro l l'
  rw [check_decomp, check_decomp]
  rw [og_rootFid _ _ (fun m m' h => by rw [check_inner ψ₁ ψ₂ hψ₁ hψ₂, if_neg h])
    (fun m m' h => by rw [check_inner ψ₁ ψ₂ hψ₁ hψ₂, if_neg h])]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [check_inner ψ₁ ψ₂ hψ₁ hψ₂, if_pos rfl]

end comb


lemma first_row (G : Matrix (ZMod q) (ZMod q) ℂ) (i : ZMod q) :
    G 0 i = (1 / (q : ℂ)) * ∑ j : ZMod q, eigenList G j * rou q (-(i * j)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have key : ∑ j : ZMod q, eigenList G j * rou q (-(i * j))
      = ∑ k : ZMod q, G 0 k * ∑ j : ZMod q, rou q ((k - i) * j) := by
    simp only [eigenList, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_assoc, ← rou_add]
    congr 2
    ring
  rw [key]
  simp only [sum_rou, mul_ite, mul_zero, sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp


lemma row_op {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι) (a : ℝ)
    (hl : HasEigenList ψ (fun j => if j = 0 then a else ((q : ℝ) - a) / ((q : ℝ) - 1)))
    (hq1 : (q : ℝ) - 1 ≠ 0) (i : ZMod q) (hi : i ≠ 0) :
    gram ψ 0 i = (((a - 1) / ((q : ℝ) - 1) : ℝ) : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [first_row (gram ψ) i]
  have h : ∀ j : ZMod q, eigenList (gram ψ) j * rou q (-(i * j)) =
      (((q : ℝ) - a) / ((q : ℝ) - 1) : ℝ) * rou q ((-i) * j) +
        (if j = 0 then ((a - ((q : ℝ) - a) / ((q : ℝ) - 1) : ℝ) : ℂ) else 0) := by
    intro j
    rw [← hl j]
    by_cases hj : j = 0
    · subst hj
      simp only [if_pos rfl, mul_zero, neg_zero, rou_zero, mul_one]
      push_cast
      ring
    · simp only [if_neg hj, add_zero]
      congr 1
      ring_nf
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rou, if_neg (neg_ne_zero.mpr hi), mul_zero,
    zero_add, Finset.sum_ite_eq' Finset.univ (0 : ZMod q), if_pos (Finset.mem_univ _)]
  have hq1' : ((q : ℂ) - 1) ≠ 0 := by
    intro h
    apply hq1
    exact_mod_cast h
  push_cast
  field_simp
  ring

lemma norm_sq_lin (α β : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(α : ℂ) + (β : ℂ) * z‖ ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β * z.re := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    linarith
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im, zero_mul, sub_zero, zero_add]
  nlinarith [h1]

lemma bound_B {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂) (d : ZMod q) :
    ∑ m, ‖(1 / (q : ℂ)) * ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ ≤
      ∑ a, ‖gram ψ₁ 0 a‖ * ‖gram ψ₂ 0 (a - d)‖ := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := by
    have := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have h : ∀ m : ZMod q, ‖(1 / (q : ℂ)) * ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ ≤
      (1 / (q : ℝ)) * ∑ a, ‖gram ψ₁ 0 a‖ * ‖gram ψ₂ 0 (a - d)‖ := by
    intro m
    rw [norm_mul]
    have e : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [norm_mul, norm_mul, norm_rou, mul_one]
  refine le_trans (Finset.sum_le_sum (fun m _ => h m)) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

lemma bound_K (G₁ G₂ : ZMod q → ℝ) (h₁ : G₁ 0 = 1) (h₂ : G₂ 0 = 1) (hn₁ : ∀ a, 0 ≤ G₁ a)
    (hn₂ : ∀ a, 0 ≤ G₂ a) :
    ∑ d ∈ univ.erase (0 : ZMod q), ∑ a, G₁ a * G₂ (a - d) ≤
      ∑ d ∈ univ.erase (0 : ZMod q), G₁ d + ∑ d ∈ univ.erase (0 : ZMod q), G₂ d +
        (∑ d ∈ univ.erase (0 : ZMod q), G₁ d) * (∑ d ∈ univ.erase (0 : ZMod q), G₂ d) := by
  set S₁ := ∑ d ∈ univ.erase (0 : ZMod q), G₁ d
  set S₂ := ∑ d ∈ univ.erase (0 : ZMod q), G₂ d
  have hT₁ : ∑ a, G₁ a = 1 + S₁ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), h₁]
  have hT₂ : ∑ a, G₂ a = 1 + S₂ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), h₂]
  rw [Finset.sum_comm]
  have hin : ∀ a : ZMod q, ∑ d ∈ univ.erase (0 : ZMod q), G₁ a * G₂ (a - d) =
      G₁ a * ((1 + S₂) - G₂ a) := by
    intro a
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _), sub_zero]
    congr 2
    rw [← hT₂]
    exact Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ => rfl)
  simp_rw [hin]
  have hdiag : 1 ≤ ∑ a, G₁ a * G₂ a := by
    have := Finset.single_le_sum (f := fun a => G₁ a * G₂ a)
      (fun a _ => mul_nonneg (hn₁ a) (hn₂ a)) (Finset.mem_univ (0 : ZMod q))
    simp only [h₁, h₂, mul_one] at this
    exact this
  have e : ∑ a, G₁ a * ((1 + S₂) - G₂ a) = (1 + S₁) * (1 + S₂) - ∑ a, G₁ a * G₂ a := by
    rw [← hT₁, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [e]
  nlinarith

end fid

lemma alg_core (q : ℝ) (hq : 2 ≤ q) (r1 r2 : ℝ) (h1l : -1 / (q - 1) ≤ r1) (h1u : r1 ≤ 1)
    (h2l : -1 / (q - 1) ≤ r2) (h2u : r2 ≤ 1) (hq23 : q = 2 ∨ 3 ≤ q) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : L ^ 2 ≤ (q - 1) * (q * ((r2 * (1 - r1)) ^ 2 + (r1 * (1 - r2)) ^ 2) -
      (r2 * (1 - r1) + r1 * (1 - r2)) ^ 2)) :
    |r1 + r2 + (q - 2) * r1 * r2| + L ≤ q * (|r1| + |r2| - |r1| * |r2|) := by
  have hn : 0 < q - 1 := by linarith
  have h1l' : -1 ≤ (q - 1) * r1 := by
    have := mul_le_mul_of_nonneg_left h1l hn.le
    rw [mul_div_cancel₀ _ hn.ne'] at this
    linarith
  have h2l' : -1 ≤ (q - 1) * r2 := by
    have := mul_le_mul_of_nonneg_left h2l hn.le
    rw [mul_div_cancel₀ _ hn.ne'] at this
    linarith
  set Q := (q - 1) * (q * ((r2 * (1 - r1)) ^ 2 + (r1 * (1 - r2)) ^ 2) -
      (r2 * (1 - r1) + r1 * (1 - r2)) ^ 2) with hQ
  suffices h : ∃ M, 0 ≤ M ∧ Q ≤ M ^ 2 ∧ |r1 + r2 + (q - 2) * r1 * r2| + M ≤ q * (|r1| + |r2| - |r1| * |r2|) by
    obtain ⟨M, hM0, hQM, hM⟩ := h
    have : L ≤ M := by nlinarith
    linarith
  clear hL hL0
  rcases le_or_gt 0 r1 with p1 | n1 <;> rcases le_or_gt 0 r2 with p2 | n2
  · -- both nonneg
    refine ⟨(q - 1) * (r1 + r2 - 2 * r1 * r2), ?_, ?_, ?_⟩
    · have : 0 ≤ r1 + r2 - 2 * r1 * r2 := by nlinarith
      positivity
    · have e : ((q - 1) * (r1 + r2 - 2 * r1 * r2)) ^ 2 - Q =
          (q - 1) * q * 2 * (r2 * (1 - r1)) * (r1 * (1 - r2)) := by rw [hQ]; ring
      have : 0 ≤ (q - 1) * q * 2 * (r2 * (1 - r1)) * (r1 * (1 - r2)) := by
        have a1 : 0 ≤ r2 * (1 - r1) := mul_nonneg p2 (by linarith)
        have a2 : 0 ≤ r1 * (1 - r2) := mul_nonneg p1 (by linarith)
        have : 0 ≤ (q - 1) * q * 2 := by positivity
        positivity
      linarith
    · rw [abs_of_nonneg p1, abs_of_nonneg p2, abs_of_nonneg (by nlinarith)]
      nlinarith
  · -- r1 ≥ 0 > r2
    refine ⟨(q - 1) * (r1 * (1 - r2) - r2 * (1 - r1)), ?_, ?_, ?_⟩
    · have : 0 ≤ r1 * (1 - r2) - r2 * (1 - r1) := by nlinarith
      positivity
    · have e : ((q - 1) * (r1 * (1 - r2) - r2 * (1 - r1))) ^ 2 - Q =
          (q - 1) * (-2 * (r2 * (1 - r1)) * (r1 * (1 - r2))) * (q - 2) := by rw [hQ]; ring
      have : 0 ≤ (q - 1) * (-2 * (r2 * (1 - r1)) * (r1 * (1 - r2))) * (q - 2) := by
        have a1 : 0 ≤ -(r2 * (1 - r1)) := by nlinarith
        have a2 : 0 ≤ r1 * (1 - r2) := mul_nonneg p1 (by linarith)
        have : 0 ≤ q - 2 := by linarith
        have : 0 ≤ -2 * (r2 * (1 - r1)) * (r1 * (1 - r2)) := by nlinarith
        positivity
      linarith
    · rw [abs_of_nonneg p1, abs_of_neg n2]
      rcases le_or_gt 0 (r1 + r2 + (q - 2) * r1 * r2) with v | v
      · rw [abs_of_nonneg v]; nlinarith
      · rw [abs_of_neg v]; nlinarith
  · -- r1 < 0 ≤ r2
    refine ⟨(q - 1) * (r2 * (1 - r1) - r1 * (1 - r2)), ?_, ?_, ?_⟩
    · have : 0 ≤ r2 * (1 - r1) - r1 * (1 - r2) := by nlinarith
      positivity
    · have e : ((q - 1) * (r2 * (1 - r1) - r1 * (1 - r2))) ^ 2 - Q =
          (q - 1) * (-2 * (r2 * (1 - r1)) * (r1 * (1 - r2))) * (q - 2) := by rw [hQ]; ring
      have : 0 ≤ (q - 1) * (-2 * (r2 * (1 - r1)) * (r1 * (1 - r2))) * (q - 2) := by
        have a1 : 0 ≤ r2 * (1 - r1) := mul_nonneg p2 (by linarith)
        have a2 : 0 ≤ -(r1 * (1 - r2)) := by nlinarith
        have : 0 ≤ q - 2 := by linarith
        have : 0 ≤ -2 * (r2 * (1 - r1)) * (r1 * (1 - r2)) := by nlinarith
        positivity
      linarith
    · rw [abs_of_neg n1, abs_of_nonneg p2]
      rcases le_or_gt 0 (r1 + r2 + (q - 2) * r1 * r2) with v | v
      · rw [abs_of_nonneg v]; nlinarith
      · rw [abs_of_neg v]; nlinarith
  · -- both negative
    obtain ⟨x, rfl⟩ : ∃ x, r1 = -x := ⟨-r1, by ring⟩
    obtain ⟨y, rfl⟩ : ∃ y, r2 = -y := ⟨-r2, by ring⟩
    have x0 : 0 < x := by linarith
    have y0 : 0 < y := by linarith
    have xn : (q - 1) * x ≤ 1 := by linarith
    have yn : (q - 1) * y ≤ 1 := by linarith
    have x1 : x ≤ 1 := by nlinarith
    have y1 : y ≤ 1 := by nlinarith
    have hxy : (q - 1) * x * y ≤ y := by nlinarith
    refine ⟨(q - 1) * (x + y) - 2 * x * y, ?_, ?_, ?_⟩
    · have h1 : 0 ≤ x * (1 - y) := mul_nonneg x0.le (by linarith)
      have h2 : 0 ≤ y * (1 - x) := mul_nonneg y0.le (by linarith)
      have h3 : 0 ≤ (q - 2) * (x + y) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have e : Q - ((q - 1) * (x + y) - 2 * x * y) ^ 2 =
          2 * x * y * q * ((q - 1) * (x + y - 1) + (q - 3) * x * y) := by
        rw [hQ]; ring
      have hf : (q - 1) * (x + y - 1) + (q - 3) * x * y ≤ 0 := by
        rcases hq23 with h2 | h3
        · subst h2
          have : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
          linarith
        · have hxy1 : x * y ≤ 1 := by
            calc x * y ≤ 1 * 1 := mul_le_mul x1 y1 y0.le zero_le_one
              _ = 1 := one_mul 1
          have h4 : 0 ≤ q - 3 := by linarith
          have h5 : 0 ≤ 1 - x * y := by linarith
          have : 0 ≤ (q - 3) * (1 - x * y) := mul_nonneg h4 h5
          nlinarith
      have h0 : 0 ≤ 2 * x * y * q :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two x0.le) y0.le) (by linarith)
      have : 2 * x * y * q * ((q - 1) * (x + y - 1) + (q - 3) * x * y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h0 hf
      linarith
    · rw [abs_of_neg n1, abs_of_neg n2]
      have v : -x + -y + (q - 2) * -x * -y < 0 := by nlinarith
      rw [abs_of_neg v]
      ring_nf
      linarith


end L22

open L22 in
/-- arXiv:2601.21330v1, Lemma 22 (Appendix F-B, PDF pp. 16–18): for symmetric q-ary PSCs `W₁, W₂` with
eigen lists `λ^{(i)} = [λ^{(i)}_0, (q−λ^{(i)}_0)/(q−1), …, (q−λ^{(i)}_0)/(q−1)]`,
`F(W₁ ⊛ W₂) = F(W₁) F(W₂)` and `F(W₁ ⊞ W₂) ≤ F(W₁) + F(W₂) − F(W₁) F(W₂)`. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂) (a₁ a₂ : ℝ)
    (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂)
    (hlam₁ : HasEigenList ψ₁ (fun j => if j = 0 then a₁ else ((q : ℝ) - a₁) / ((q : ℝ) - 1)))
    (hlam₂ : HasEigenList ψ₂ (fun j => if j = 0 then a₂ else ((q : ℝ) - a₂) / ((q : ℝ) - 1))) :
    chanFid (bitComb (pureChan ψ₁) (pureChan ψ₂)) =
        chanFid (pureChan ψ₁) * chanFid (pureChan ψ₂) ∧
    chanFid (checkComb (pureChan ψ₁) (pureChan ψ₂)) ≤
        chanFid (pureChan ψ₁) + chanFid (pureChan ψ₂) -
          chanFid (pureChan ψ₁) * chanFid (pureChan ψ₂) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq1p : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq23 : (q : ℝ) = 2 ∨ 3 ≤ (q : ℝ) := by
    rcases Nat.lt_or_ge q 3 with h | h
    · left
      have : q = 2 := by omega
      rw [this]
      norm_num
    · right
      exact_mod_cast h
  haveI : Fact (1 < q) := ⟨by omega⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hcard : ((univ.erase (0 : ZMod q)).card : ℝ) = (q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Nat.cast_sub (by omega)]
    simp
  -- ranges of the parameters
  have hrange : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι) (a : ℝ),
      IsSymPSC ψ →
      HasEigenList ψ (fun j => if j = 0 then a else ((q : ℝ) - a) / ((q : ℝ) - 1)) →
      -1 / ((q : ℝ) - 1) ≤ (a - 1) / ((q : ℝ) - 1) ∧ (a - 1) / ((q : ℝ) - 1) ≤ 1 := by
    intro ι _ _ ψ a hψ hl
    obtain ⟨⟨hnn, -⟩, -, -⟩ := (QaryBPQM.lemma_7 hq).2 ψ ψ _ hψ hψ hl hl
    have ha0 : 0 ≤ a := by have := hnn 0; simpa using this
    have hb0 : 0 ≤ ((q : ℝ) - a) / ((q : ℝ) - 1) := by have := hnn 1; simpa [h10] using this
    have haq : a ≤ q := by
      have := (div_nonneg_iff.mp hb0)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    constructor
    · rw [div_le_div_iff_of_pos_right hq1p]; linarith
    · rw [div_le_one hq1p]; linarith
  set r₁ := (a₁ - 1) / ((q : ℝ) - 1) with hr₁
  set r₂ := (a₂ - 1) / ((q : ℝ) - 1) with hr₂
  obtain ⟨h1l, h1u⟩ := hrange ψ₁ a₁ hψ₁ hlam₁
  obtain ⟨h2l, h2u⟩ := hrange ψ₂ a₂ hψ₂ hlam₂
  have hg₁ : ∀ i, i ≠ 0 → gram ψ₁ 0 i = (r₁ : ℂ) := fun i hi => row_op ψ₁ a₁ hlam₁ hq1 i hi
  have hg₂ : ∀ i, i ≠ 0 → gram ψ₂ 0 i = (r₂ : ℂ) := fun i hi => row_op ψ₂ a₂ hlam₂ hq1 i hi
  have hG0 : ∀ {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι), IsSymPSC ψ →
      gram ψ 0 0 = 1 := by
    intro ι _ ψ hψ
    simp only [gram]
    rw [inner_self_eq_norm_sq_to_K, hψ.1 0]
    simp
  have hF₁ : chanFid (pureChan ψ₁) = |r₁| := by
    rw [fid_pure ψ₁ hψ₁]
    rw [Finset.sum_congr rfl (fun d hd => by rw [hg₁ d (Finset.ne_of_mem_erase hd)])]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Complex.norm_real, Real.norm_eq_abs]
    field_simp
  have hF₂ : chanFid (pureChan ψ₂) = |r₂| := by
    rw [fid_pure ψ₂ hψ₂]
    rw [Finset.sum_congr rfl (fun d hd => by rw [hg₂ d (Finset.ne_of_mem_erase hd)])]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Complex.norm_real, Real.norm_eq_abs]
    field_simp
  rw [hF₁, hF₂]
  constructor
  · rw [fid_bit ψ₁ ψ₂ hψ₁ hψ₂]
    rw [Finset.sum_congr rfl (fun d hd => by
      rw [hg₁ d (Finset.ne_of_mem_erase hd), hg₂ d (Finset.ne_of_mem_erase hd)])]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    field_simp
  · rw [fid_check ψ₁ ψ₂ hψ₁ hψ₂]
    set T := |r₁| + |r₂| - |r₁| * |r₂| with hT
    have hd : ∀ d ∈ univ.erase (0 : ZMod q), ∑ m, ‖(1 / (q : ℂ)) *
        ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ ≤ T := by
      intro d hd
      have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
      have hterm : ∀ m a : ZMod q, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m) =
          ((r₁ * r₂ : ℝ) : ℂ) * rou q (a * m) +
          (if a = d then ((r₁ * (1 - r₂) : ℝ) : ℂ) * rou q (d * m) else 0) +
          (if a = 0 then ((r₂ * (1 - r₁) : ℝ) : ℂ) else 0) := by
        intro m a
        by_cases ha0 : a = 0
        · subst ha0
          have hne : (0 : ZMod q) ≠ d := Ne.symm hd0
          rw [if_neg hne, if_pos rfl, hG0 ψ₁ hψ₁, hg₂ _ (by simpa using hd0)]
          simp only [zero_mul, rou_zero, mul_one, one_mul, add_zero]
          push_cast
          ring
        · by_cases had : a = d
          · subst had
            rw [if_pos rfl, if_neg ha0, sub_self, hG0 ψ₂ hψ₂, hg₁ _ ha0]
            push_cast
            ring
          · rw [if_neg had, if_neg ha0, hg₁ _ ha0, hg₂ _ (sub_ne_zero.mpr had)]
            push_cast
            ring
      have hV : ∀ m : ZMod q, ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m) =
          ((r₁ * r₂ : ℝ) : ℂ) * ∑ a, rou q (a * m) + ((r₁ * (1 - r₂) : ℝ) : ℂ) * rou q (d * m) +
            ((r₂ * (1 - r₁) : ℝ) : ℂ) := by
        intro m
        rw [Finset.sum_congr rfl (fun a _ => hterm m a), Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
      set α := r₂ * (1 - r₁) with hα
      set β := r₁ * (1 - r₂) with hβ
      have hS : ∀ m : ZMod q, ∑ a, rou q (a * m) = if m = 0 then (q : ℂ) else 0 := by
        intro m
        rw [← sum_rou q m]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [mul_comm]
      -- split off m = 0
      have hsplit : ∑ m, ‖(1 / (q : ℂ)) * ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ =
          (1 / (q : ℝ)) * (|r₁ + r₂ + ((q : ℝ) - 2) * r₁ * r₂| +
            ∑ m ∈ univ.erase (0 : ZMod q), ‖(α : ℂ) + (β : ℂ) * rou q (d * m)‖) := by
        have e1 : ∀ m, ‖(1 / (q : ℂ)) * ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ =
            (1 / (q : ℝ)) * ‖∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖ := by
          intro m
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
        simp_rw [e1]
        rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
        congr 2
        · rw [hV, hS, if_pos rfl, mul_zero, rou_zero, mul_one]
          have : ((r₁ * r₂ : ℝ) : ℂ) * (q : ℂ) + (β : ℂ) + (α : ℂ) =
              ((r₁ + r₂ + ((q : ℝ) - 2) * r₁ * r₂ : ℝ) : ℂ) := by
            rw [hα, hβ]; push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        · refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [hV, hS, if_neg (Finset.ne_of_mem_erase hm), mul_zero, zero_add, add_comm]
      rw [hsplit]
      set L := ∑ m ∈ univ.erase (0 : ZMod q), ‖(α : ℂ) + (β : ℂ) * rou q (d * m)‖ with hL
      have hL0 : 0 ≤ L := Finset.sum_nonneg (fun m _ => norm_nonneg _)
      have hsq : ∀ m : ZMod q, ‖(α : ℂ) + (β : ℂ) * rou q (d * m)‖ ^ 2 =
          α ^ 2 + β ^ 2 + 2 * α * β * (rou q (d * m)).re := fun m => norm_sq_lin α β _ (norm_rou _)
      have hsum2 : ∑ m ∈ univ.erase (0 : ZMod q), ‖(α : ℂ) + (β : ℂ) * rou q (d * m)‖ ^ 2 =
          q * (α ^ 2 + β ^ 2) - (α + β) ^ 2 := by
        have htot : ∑ m, ‖(α : ℂ) + (β : ℂ) * rou q (d * m)‖ ^ 2 = q * (α ^ 2 + β ^ 2) := by
          simp_rw [hsq]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hre : ∑ m : ZMod q, (rou q (d * m)).re = 0 := by
            rw [← Complex.re_sum, sum_rou, if_neg hd0]
            simp
          rw [hre, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have h0 : ‖(α : ℂ) + (β : ℂ) * rou q (d * 0)‖ ^ 2 = (α + β) ^ 2 := by
          rw [mul_zero, rou_zero, mul_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
        rw [← htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), h0]
        ring
      have hCS : L ^ 2 ≤ ((q : ℝ) - 1) * (q * (α ^ 2 + β ^ 2) - (α + β) ^ 2) := by
        have := sq_sum_le_card_mul_sum_sq (s := univ.erase (0 : ZMod q))
          (f := fun m => ‖(α : ℂ) + (β : ℂ) * rou q (d * m)‖)
        rw [hcard, hsum2] at this
        exact this
      have key := alg_core (q : ℝ) hq2 r₁ r₂ h1l h1u h2l h2u hq23 L hL0 (by rw [hα, hβ] at hCS; exact hCS)
      rw [hT]
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hqpos]
      linarith
    calc 1 / ((q : ℝ) - 1) * ∑ d ∈ univ.erase (0 : ZMod q), ∑ m, ‖(1 / (q : ℂ)) *
          ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)‖
        ≤ 1 / ((q : ℝ) - 1) * ∑ d ∈ univ.erase (0 : ZMod q), T :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd) (by positivity)
      _ = T := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          field_simp
