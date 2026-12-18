-- Prove2me | solution 1 for QaryBPQM.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:51:33.722486+00:00
-- url     : https://prove2.me/submissions/0105aca9-158c-4383-8a44-adde433dcf8c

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

namespace L12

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


lemma check_inner_gen {E₁ E₂ : Type} [Fintype E₁] [Fintype E₂]
    (φ₁ φ₁' : ZMod q → EuclideanSpace ℂ E₁) (φ₂ φ₂' : ZMod q → EuclideanSpace ℂ E₂)
    (c₁ c₂ : ZMod q → ℂ) (h₁ : ∀ a b, ⟪φ₁ a, φ₁' b⟫_ℂ = c₁ (b - a))
    (h₂ : ∀ a b, ⟪φ₂ a, φ₂' b⟫_ℂ = c₂ (b - a)) (m m' l l' : ZMod q) :
    ⟪Xc φ₁ φ₂ m l, Xc φ₁' φ₂' m' l'⟫_ℂ = if m = m' then (1 / (q : ℂ)) *
      ∑ a, c₁ a * c₂ (a - (l' - l)) * rou q (a * m) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold Xc
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_tensor]
  simp_rw [h₁, h₂]
  have hre : ∀ u : ZMod q, ∑ u', conj (1 / (q : ℂ) * rou q (u * m)) *
      (1 / q * rou q (u' * m') * (c₁ (u' - u) * c₂ (u' - l' - (u - l)))) =
      (1 / (q : ℂ)) ^ 2 * rou q ((m' - m) * u) *
        ∑ a, c₁ a * c₂ (a - (l' - l)) * rou q (a * m') := by
    intro u
    rw [(Fintype.sum_equiv (Equiv.addLeft u) (fun a => conj (1 / (q : ℂ) * rou q (u * m)) *
      (1 / q * rou q ((u + a) * m') * (c₁ ((u + a) - u) *
        c₂ ((u + a) - l' - (u - l))))) _ (fun a => rfl)).symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_mul, rou_conj, map_div₀, map_one, Complex.conj_natCast]
    rw [show u + a - u = a by ring, show u + a - l' - (u - l) = a - (l' - l) by ring]
    have e : rou q (-(u * m)) * rou q ((u + a) * m') = rou q ((m' - m) * u) * rou q (a * m') := by
      rw [← rou_add, ← rou_add]
      congr 1
      ring
    calc 1 / (q : ℂ) * rou q (-(u * m)) *
          (1 / q * rou q ((u + a) * m') * (c₁ a * c₂ (a - (l' - l))))
        = (1 / (q : ℂ)) ^ 2 * (rou q (-(u * m)) * rou q ((u + a) * m')) *
            (c₁ a * c₂ (a - (l' - l))) := by ring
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


section herald

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]

/-- The heralded output vectors `√p_x |ψ^x_j⟩ ⊗ |x⟩`. -/
noncomputable def hv (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (x : X) (j : ZMod q) :
    EuclideanSpace ℂ (κ × X) :=
  ((Real.sqrt (p x) : ℝ) : ℂ) • tensorVec (ψ x j) (EuclideanSpace.single x 1)

lemma pureDM_smul' {n : Type} (c : ℂ) (φ : EuclideanSpace ℂ n) :
    pureDM (c • φ) = (c * conj c) • pureDM φ := by
  ext i j
  simp [pureDM]
  ring

lemma pureDM_single (x : X) :
    pureDM (EuclideanSpace.single x (1 : ℂ)) = Matrix.single x x (1 : ℂ) := by
  ext i j
  simp only [pureDM, EuclideanSpace.single_apply, Matrix.single_apply]
  by_cases h1 : i = x <;> by_cases h2 : j = x
  · subst h1; subst h2; simp
  · have h3 : ¬ x = j := fun h => h2 h.symm
    simp [h1, h2, h3]
  · have h3 : ¬ x = i := fun h => h1 h.symm
    simp [h1, h2, h3]
  · have h3 : ¬ x = i := fun h => h1 h.symm
    simp [h1, h2, h3]

lemma heraldOut_eq (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (hp : ∀ x, 0 ≤ p x)
    (j : ZMod q) : heraldOut p ψ j = ∑ x, pureDM (hv p ψ x j) := by
  unfold heraldOut hv
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pureDM_smul', ← kron_pureDM, pureDM_single, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp x)]

lemma inner_hv (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (hp : ∀ x, 0 ≤ p x)
    (x y : X) (j j' : ZMod q) :
    ⟪hv p ψ x j, hv p ψ y j'⟫_ℂ = if x = y then ((p x : ℝ) : ℂ) * ⟪ψ x j, ψ x j'⟫_ℂ else 0 := by
  unfold hv
  rw [inner_smul_left, inner_smul_right, inner_tensor, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos rfl, Complex.conj_ofReal, map_one, one_mul, mul_one, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hp x)]
  · rw [if_neg h, if_neg h]
    simp

lemma fid_herald (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (hH : IsHeraldedSymMix p ψ) :
    chanFid (heraldOut p ψ) = (1 / ((q : ℝ) - 1)) *
      ∑ d ∈ univ.erase (0 : ZMod q), ∑ x, p x * ‖gram (ψ x) 0 d‖ := by
  have hp := hH.1.1
  apply chanFid_shift
  intro u u'
  rw [heraldOut_eq p ψ hp, heraldOut_eq p ψ hp]
  simp only [pureDM_eq_kb]
  rw [og_rootFid _ _ (fun x y h => by rw [inner_hv p ψ hp, if_neg h])
    (fun x y h => by rw [inner_hv p ψ hp, if_neg h])]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [inner_hv p ψ hp, if_pos rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hp x)]
  congr 1
  exact congrArg norm ((hH.2 x).2 u u')

lemma kron_sum {n₁ n₂ K L : Type} [Fintype K] [Fintype L] (A : K → Matrix n₁ n₁ ℂ)
    (B : L → Matrix n₂ n₂ ℂ) :
    (∑ k, A k) ⊗ₖ (∑ k', B k') = ∑ k, ∑ k', A k ⊗ₖ B k' := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply]
  rw [Finset.sum_mul_sum]

end herald

section proj

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)

lemma fourier_inv_gen {E : Type} [AddCommGroup E] [Module ℂ E] (F : ZMod q → E) (l : ZMod q) :
    F l = (1 / (q : ℂ)) • ∑ k, rou q (-(l * k)) • ∑ l', rou q (l' * k) • F l' := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have inner : ∑ k, rou q (-(l * k)) • ∑ l', rou q (l' * k) • F l' = (q : ℂ) • F l := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have h : ∀ b : ZMod q, ∑ k : ZMod q, rou q (-(l * k)) * rou q (b * k) =
        if b - l = 0 then (q : ℂ) else 0 := by
      intro b
      rw [← sum_rou q (b - l)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← rou_add]
      congr 1
      ring
    simp_rw [h]
    rw [Finset.sum_eq_single l]
    · rw [sub_self, if_pos rfl]
    · intro b _ hb
      rw [if_neg (sub_ne_zero.mpr hb), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [inner, smul_smul, one_div, inv_mul_cancel₀ hq0, one_smul]

/-- Fourier components of the check outputs in the parameter `l`. -/
noncomputable def Yv (m k : ZMod q) : EuclideanSpace ℂ (ι₁ × ι₂) :=
  ∑ l, rou q (l * k) • Xc ψ₁ ψ₂ m l

lemma Y_orth (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m k m' k' : ZMod q)
    (h : (m, k) ≠ (m', k')) : ⟪Yv ψ₁ ψ₂ m k, Yv ψ₁ ψ₂ m' k'⟫_ℂ = 0 := by
  unfold Yv
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, check_inner ψ₁ ψ₂ hψ₁ hψ₂]
  by_cases hm : m = m'
  · subst hm
    have hk : k ≠ k' := fun hk => h (by rw [hk])
    simp only [if_pos rfl]
    set C : ZMod q → ℂ := fun d => 1 / (q : ℂ) *
      ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m) with hC
    have e : ∀ l : ZMod q, ∑ l' : ZMod q, conj (rou q (l * k)) * (rou q (l' * k') * C (l' - l)) =
        rou q ((k' - k) * l) * ∑ d, rou q (d * k') * C d := by
      intro l
      rw [(Fintype.sum_equiv (Equiv.addLeft l) (fun d => conj (rou q (l * k)) *
        (rou q ((l + d) * k') * C ((l + d) - l))) _ (fun d => rfl)).symm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [rou_conj, show l + d - l = d by ring]
      have : rou q (-(l * k)) * rou q ((l + d) * k') = rou q ((k' - k) * l) * rou q (d * k') := by
        rw [← rou_add, ← rou_add]; congr 1; ring
      calc rou q (-(l * k)) * (rou q ((l + d) * k') * C d)
          = (rou q (-(l * k)) * rou q ((l + d) * k')) * C d := by ring
        _ = _ := by rw [this]; ring
    have hgoal : ∀ l l' : ZMod q, (1 / (q : ℂ) *
        ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - (l' - l)) * rou q (a * m)) = C (l' - l) := fun l l' => rfl
    simp only [↓reduceIte]
    simp_rw [hgoal, e]
    rw [← Finset.sum_mul, sum_rou, if_neg (sub_ne_zero.mpr (Ne.symm hk)), zero_mul]
  · simp only [if_neg hm, mul_zero, Finset.sum_const_zero]

lemma kb_mulVec {n : Type} [Fintype n] (a b x : EuclideanSpace ℂ n) :
    kb a b *ᵥ x.ofLp = ⟪b, x⟫_ℂ • a.ofLp := by
  ext i
  simp only [kb, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- Orthogonal projection onto the `m`-th Fourier block. -/
noncomputable def Pm (m : ZMod q) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  ∑ k, (((‖Yv ψ₁ ψ₂ m k‖ ^ 2)⁻¹ : ℝ) : ℂ) • kb (Yv ψ₁ ψ₂ m k) (Yv ψ₁ ψ₂ m k)

lemma Pm_Y (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m m' k' : ZMod q) :
    Pm ψ₁ ψ₂ m *ᵥ (Yv ψ₁ ψ₂ m' k').ofLp = if m = m' then (Yv ψ₁ ψ₂ m' k').ofLp else 0 := by
  unfold Pm
  rw [Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, kb_mulVec, smul_smul]
  by_cases hm : m = m'
  · subst hm
    rw [if_pos rfl, Finset.sum_eq_single k']
    · by_cases h0 : Yv ψ₁ ψ₂ m k' = 0
      · rw [h0]; simp
      · have hn : ‖Yv ψ₁ ψ₂ m k'‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        rw [inner_self_eq_norm_sq_to_K]
        have : (((‖Yv ψ₁ ψ₂ m k'‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((‖Yv ψ₁ ψ₂ m k'‖ : ℝ) : ℂ) ^ 2 = 1 := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hn),
            Complex.ofReal_one]
        erw [this]
        rw [one_smul]
    · intro b _ hb
      rw [Y_orth ψ₁ ψ₂ hψ₁ hψ₂ m b m k' (fun h => hb (Prod.ext_iff.mp h).2), mul_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro b _
    rw [Y_orth ψ₁ ψ₂ hψ₁ hψ₂ m b m' k' (fun h => hm (Prod.ext_iff.mp h).1), mul_zero, zero_smul]

lemma Pm_X (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m n l : ZMod q) :
    Pm ψ₁ ψ₂ m *ᵥ (Xc ψ₁ ψ₂ n l).ofLp = if m = n then (Xc ψ₁ ψ₂ n l).ofLp else 0 := by
  have hX : Xc ψ₁ ψ₂ n l = (1 / (q : ℂ)) • ∑ k, rou q (-(l * k)) • Yv ψ₁ ψ₂ n k :=
    fourier_inv_gen (fun l => Xc ψ₁ ψ₂ n l) l
  rw [hX, WithLp.ofLp_smul, WithLp.ofLp_sum, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pm_Y ψ₁ ψ₂ hψ₁ hψ₂]
  by_cases hm : m = n
  · simp only [if_pos hm, WithLp.ofLp_smul, WithLp.ofLp_sum]
  · simp only [if_neg hm, smul_zero, Finset.sum_const_zero]

lemma kb_conjTranspose {n : Type} (a b : EuclideanSpace ℂ n) : (kb a b)ᴴ = kb b a := by
  ext i j
  simp [kb, Matrix.conjTranspose_apply, mul_comm]

lemma kb_mul {n : Type} [Fintype n] (a b : EuclideanSpace ℂ n) (M : Matrix n n ℂ) :
    kb a b * M = kb a (WithLp.toLp 2 (Mᴴ *ᵥ b.ofLp)) := by
  ext i j
  simp only [kb, Matrix.mul_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, map_sum, map_mul, RCLike.star_def, Complex.conj_conj,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma Pm_herm (m : ZMod q) : (Pm ψ₁ ψ₂ m)ᴴ = Pm ψ₁ ψ₂ m := by
  unfold Pm
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.conjTranspose_smul, kb_conjTranspose, Complex.star_def, Complex.conj_ofReal]

lemma Pm_mul (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m m' : ZMod q) :
    Pm ψ₁ ψ₂ m * Pm ψ₁ ψ₂ m' = if m' = m then Pm ψ₁ ψ₂ m else 0 := by
  conv_lhs => rw [Pm]
  rw [Finset.sum_mul]
  simp_rw [Matrix.smul_mul, kb_mul, Pm_herm, Pm_Y ψ₁ ψ₂ hψ₁ hψ₂]
  by_cases h : m' = m
  · rw [if_pos h]
    simp only [if_pos h, WithLp.toLp_ofLp]
    rfl
  · rw [if_neg h]
    simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    have : kb (Yv ψ₁ ψ₂ m k) (WithLp.toLp 2 (0 : ι₁ × ι₂ → ℂ)) = 0 := by
      ext i j; simp [kb]
    rw [this, smul_zero]

/-- The complete family of orthogonal projections: block `0` also absorbs the complement. -/
noncomputable def Qm (m : ZMod q) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  Pm ψ₁ ψ₂ m + (if m = 0 then 1 - ∑ m', Pm ψ₁ ψ₂ m' else 0)

lemma sum_Q : ∑ m, Qm ψ₁ ψ₂ m = 1 := by
  unfold Qm
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : ZMod q), if_pos (Finset.mem_univ _)]
  abel

lemma Q_herm (m : ZMod q) : (Qm ψ₁ ψ₂ m)ᴴ = Qm ψ₁ ψ₂ m := by
  unfold Qm
  rw [Matrix.conjTranspose_add, Pm_herm]
  split_ifs
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
    simp_rw [Pm_herm]
  · rw [Matrix.conjTranspose_zero]

lemma P_S (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m : ZMod q) :
    Pm ψ₁ ψ₂ m * ∑ m', Pm ψ₁ ψ₂ m' = Pm ψ₁ ψ₂ m := by
  rw [Finset.mul_sum]
  simp_rw [Pm_mul ψ₁ ψ₂ hψ₁ hψ₂]
  rw [Finset.sum_ite_eq' Finset.univ m, if_pos (Finset.mem_univ _)]

lemma S_P (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m : ZMod q) :
    (∑ m', Pm ψ₁ ψ₂ m') * Pm ψ₁ ψ₂ m = Pm ψ₁ ψ₂ m := by
  rw [Finset.sum_mul]
  simp_rw [Pm_mul ψ₁ ψ₂ hψ₁ hψ₂]
  rw [Finset.sum_ite_eq Finset.univ m, if_pos (Finset.mem_univ _)]

lemma S_S (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) :
    (∑ m', Pm ψ₁ ψ₂ m') * (∑ m', Pm ψ₁ ψ₂ m') = ∑ m', Pm ψ₁ ψ₂ m' := by
  conv_lhs => rw [Finset.sum_mul]
  simp_rw [P_S ψ₁ ψ₂ hψ₁ hψ₂]

lemma Q_sq (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m : ZMod q) :
    Qm ψ₁ ψ₂ m * Qm ψ₁ ψ₂ m = Qm ψ₁ ψ₂ m := by
  unfold Qm
  have hP := Pm_mul ψ₁ ψ₂ hψ₁ hψ₂ m m
  rw [if_pos rfl] at hP
  split_ifs with h
  · simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, hP,
      P_S ψ₁ ψ₂ hψ₁ hψ₂, S_P ψ₁ ψ₂ hψ₁ hψ₂, S_S ψ₁ ψ₂ hψ₁ hψ₂]
    abel
  · rw [add_zero, hP]

lemma Q_X (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (m n l : ZMod q) :
    Qm ψ₁ ψ₂ m *ᵥ (Xc ψ₁ ψ₂ n l).ofLp = if m = n then (Xc ψ₁ ψ₂ n l).ofLp else 0 := by
  unfold Qm
  rw [Matrix.add_mulVec, Pm_X ψ₁ ψ₂ hψ₁ hψ₂]
  split_ifs with h1 h2 h2
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
    simp_rw [Pm_X ψ₁ ψ₂ hψ₁ hψ₂]
    rw [Finset.sum_ite_eq' Finset.univ n, if_pos (Finset.mem_univ _), sub_self, add_zero]
  · rw [Matrix.zero_mulVec, add_zero]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
    simp_rw [Pm_X ψ₁ ψ₂ hψ₁ hψ₂]
    rw [Finset.sum_ite_eq' Finset.univ n, if_pos (Finset.mem_univ _), sub_self, add_zero]
  · rw [Matrix.zero_mulVec, add_zero]

/-- The isometry `V x = Σ_m (Q_m x) ⊗ |m⟩`. -/
noncomputable def Vm : Matrix ((ι₁ × ι₂) × ZMod q) (ι₁ × ι₂) ℂ :=
  fun km i => Qm ψ₁ ψ₂ km.2 km.1 i

lemma VhV (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) : (Vm ψ₁ ψ₂)ᴴ * Vm ψ₁ ψ₂ = 1 := by
  have h : ∀ i j, ((Vm ψ₁ ψ₂)ᴴ * Vm ψ₁ ψ₂) i j = (∑ m, (Qm ψ₁ ψ₂ m)ᴴ * Qm ψ₁ ψ₂ m) i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vm, Matrix.sum_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  ext i j
  rw [h]
  simp_rw [Q_herm, Q_sq ψ₁ ψ₂ hψ₁ hψ₂, sum_Q]

lemma V_X (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) (n l : ZMod q) :
    Vm ψ₁ ψ₂ *ᵥ (Xc ψ₁ ψ₂ n l).ofLp =
      (tensorVec (Xc ψ₁ ψ₂ n l) (EuclideanSpace.single n (1 : ℂ))).ofLp := by
  ext ⟨k, m⟩
  have h := congrFun (Q_X ψ₁ ψ₂ hψ₁ hψ₂ m n l) k
  simp only [Matrix.mulVec, dotProduct, Vm] at h ⊢
  rw [h]
  simp only [tensorVec, PiLp.toLp_apply, EuclideanSpace.single_apply]
  split_ifs <;> simp

lemma conj_kb_rect {m' n : Type} [Fintype m'] [Fintype n] (V : Matrix m' n ℂ)
    (a b : EuclideanSpace ℂ n) :
    V * kb a b * Vᴴ = kb (WithLp.toLp 2 (V *ᵥ a.ofLp)) (WithLp.toLp 2 (V *ᵥ b.ofLp)) := by
  ext i j
  simp only [kb, Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
  simp only [RCLike.star_def]
  ring

lemma tensor_smul_left' {n₁ n₂ : Type} (c : ℂ) (a : EuclideanSpace ℂ n₁) (b : EuclideanSpace ℂ n₂) :
    tensorVec (c • a) b = c • tensorVec a b := by
  ext ⟨i, i'⟩
  simp [tensorVec, mul_assoc]

lemma double_sum (lam₁ lam₂ : ZMod q → ℝ) (hlam₁ : HasEigenList ψ₁ lam₁)
    (hlam₂ : HasEigenList ψ₂ lam₂) (m k : ZMod q) :
    ∑ d, ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m) * rou q (d * k) =
      ((lam₁ (m + k) * lam₂ (-k) : ℝ) : ℂ) := by
  rw [Finset.sum_comm]
  have h2 : ∀ a : ZMod q, ∑ d, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m) * rou q (d * k) =
      gram ψ₁ 0 a * rou q (a * (m + k)) * ((lam₂ (-k) : ℝ) : ℂ) := by
    intro a
    rw [hlam₂ (-k), eigenList, Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.subLeft a) (fun e => gram ψ₁ 0 a * gram ψ₂ 0 (a - (a - e)) *
      rou q (a * m) * rou q ((a - e) * k)) _ (fun e => rfl)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [show a - (a - e) = e by ring]
    have : rou q (a * m) * rou q ((a - e) * k) = rou q (a * (m + k)) * rou q (e * -k) := by
      rw [← rou_add, ← rou_add]; congr 1; ring
    calc gram ψ₁ 0 a * gram ψ₂ 0 e * rou q (a * m) * rou q ((a - e) * k)
        = gram ψ₁ 0 a * gram ψ₂ 0 e * (rou q (a * m) * rou q ((a - e) * k)) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [h2]
  rw [← Finset.sum_mul, Complex.ofReal_mul, hlam₁ (m + k), eigenList]

lemma diag_sum (lam₁ lam₂ : ZMod q → ℝ) (hlam₁ : HasEigenList ψ₁ lam₁)
    (hlam₂ : HasEigenList ψ₂ lam₂) (m : ZMod q) :
    ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - 0) * rou q (a * m) =
      (1 / (q : ℂ)) * ∑ k, ((lam₁ (m + k) * lam₂ (-k) : ℝ) : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [Finset.sum_congr rfl (fun k _ => (double_sum ψ₁ ψ₂ lam₁ lam₂ hlam₁ hlam₂ m k).symm)]
  rw [Finset.sum_comm]
  have h : ∀ d : ZMod q, ∑ k, ∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m) * rou q (d * k) =
      (∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)) * (if d = 0 then (q : ℂ) else 0) := by
    intro d
    rw [← sum_rou q d, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun d _ => h d)]
  have h2 : ∑ d : ZMod q, (∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - d) * rou q (a * m)) *
      (if d = 0 then (q : ℂ) else 0) =
      (∑ a, gram ψ₁ 0 a * gram ψ₂ 0 (a - 0) * rou q (a * m)) * (q : ℂ) := by
    rw [Finset.sum_eq_single (0 : ZMod q)]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2]
  field_simp

end proj

lemma nonempty_of_unit {ι : Type} [Fintype ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : v = 0 := by
    ext i
    exact h.elim i
  rw [this, norm_zero] at hv
  exact zero_ne_one hv

end fid

end L12

open L12 in
/-- arXiv:2601.21330v1, Lemma 12 (PDF p. 3; proof Appendix E-A, PDF pp. 12–14): for symmetric q-ary
PSCs `W₁, W₂` with eigen lists `λ₁, λ₂`, the check-node combined channel `W₁ ⊞ W₂` decomposes, up to
isometric equivalence, into the ensemble `{p^⊞_m, W^⊞_m}_{m ∈ [q]}` of symmetric q-ary PSCs: there are
an isometry `V` and symmetric q-ary PSCs `W^⊞_m : l ↦ |φ^m_l⟩⟨φ^m_l|` with
`V [W₁ ⊞ W₂](l) V† = Σ_m p^⊞_m W^⊞_m(l) ⊗ |m⟩⟨m|` for every `l`, where
`p^⊞_m = (1/q²) Σ_j λ^{(1)}_{m+j} λ^{(2)}_{−j}` is a probability distribution on `[q]` and, whenever
`p^⊞_m > 0`, `W^⊞_m` has eigen list `λ^{(⊞,m)}_j = λ^{(1)}_{m+j} λ^{(2)}_{−j}/(q p^⊞_m)`. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)
    (lam₁ lam₂ : ZMod q → ℝ) (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂)
    (hlam₁ : HasEigenList ψ₁ lam₁) (hlam₂ : HasEigenList ψ₂ lam₂) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (φ : ZMod q → ZMod q → EuclideanSpace ℂ κ) (V : Matrix (κ × ZMod q) (ι₁ × ι₂) ℂ),
      Vᴴ * V = 1 ∧
      IsProbVec (checkWeight lam₁ lam₂) ∧
      (∀ m : ZMod q, IsSymPSC (φ m)) ∧
      (∀ m : ZMod q, 0 < checkWeight lam₁ lam₂ m →
        HasEigenList (φ m) (checkEigen lam₁ lam₂ m)) ∧
      ∀ l : ZMod q, V * checkComb (pureChan ψ₁) (pureChan ψ₂) l * Vᴴ =
        heraldOut (checkWeight lam₁ lam₂) φ l := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := by
    have := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  obtain ⟨⟨hl₁0, hl₁1⟩, -, -⟩ := (QaryBPQM.lemma_7 hq).2 ψ₁ ψ₁ lam₁ hψ₁ hψ₁ hlam₁ hlam₁
  obtain ⟨⟨hl₂0, hl₂1⟩, -, -⟩ := (QaryBPQM.lemma_7 hq).2 ψ₂ ψ₂ lam₂ hψ₂ hψ₂ hlam₂ hlam₂
  obtain ⟨i₁⟩ := nonempty_of_unit (ψ₁ 0) (hψ₁.1 0)
  obtain ⟨i₂⟩ := nonempty_of_unit (ψ₂ 0) (hψ₂.1 0)
  set p := checkWeight lam₁ lam₂ with hpdef
  have hp0 : ∀ m, 0 ≤ p m := by
    intro m
    simp only [hpdef, checkWeight]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hl₁0 _) (hl₂0 _))
  have hp1 : ∑ m, p m = 1 := by
    simp only [hpdef, checkWeight]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ j : ZMod q, ∑ m, lam₁ (m + j) * lam₂ (-j) = q * lam₂ (-j) := by
      intro j
      rw [← Finset.sum_mul, ← hl₁1]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight j) _ _ (fun _ => rfl)
    simp_rw [h1]
    rw [← Finset.mul_sum]
    have h2 : ∑ j : ZMod q, lam₂ (-j) = q := by
      rw [← hl₂1]
      exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
    rw [h2]
    field_simp
  -- the norms of the Fourier components
  have hnorm : ∀ m l, ⟪Xc ψ₁ ψ₂ m l, Xc ψ₁ ψ₂ m l⟫_ℂ = ((p m : ℝ) : ℂ) := by
    intro m l
    rw [check_inner ψ₁ ψ₂ hψ₁ hψ₂, if_pos rfl, sub_self, diag_sum ψ₁ ψ₂ lam₁ lam₂ hlam₁ hlam₂]
    simp only [hpdef, checkWeight]
    push_cast
    field_simp
  have hnormr : ∀ m l, ‖Xc ψ₁ ψ₂ m l‖ = Real.sqrt (p m) := by
    intro m l
    have h := hnorm m l
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖Xc ψ₁ ψ₂ m l‖ ^ 2 = p m := by
      have : ((‖Xc ψ₁ ψ₂ m l‖ ^ 2 : ℝ) : ℂ) = ((p m : ℝ) : ℂ) := by push_cast; exact h
      exact Complex.ofReal_injective this
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  -- the component states
  set φ : ZMod q → ZMod q → EuclideanSpace ℂ (ι₁ × ι₂) := fun m l =>
    if 0 < p m then (((Real.sqrt (p m))⁻¹ : ℝ) : ℂ) • Xc ψ₁ ψ₂ m l
    else EuclideanSpace.single (i₁, i₂) 1 with hφ
  have hX : ∀ m l, Xc ψ₁ ψ₂ m l = ((Real.sqrt (p m) : ℝ) : ℂ) • φ m l := by
    intro m l
    simp only [hφ]
    split_ifs with h
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne',
        Complex.ofReal_one, one_smul]
    · have hpm : p m = 0 := le_antisymm (not_lt.mp h) (hp0 m)
      have : ‖Xc ψ₁ ψ₂ m l‖ = 0 := by rw [hnormr, hpm, Real.sqrt_zero]
      rw [norm_eq_zero.mp this, hpm, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
  have hgram : ∀ m, 0 < p m → ∀ a b, ⟪φ m a, φ m b⟫_ℂ = (1 / ((p m : ℝ) : ℂ)) *
      ((1 / (q : ℂ)) * ∑ c, gram ψ₁ 0 c * gram ψ₂ 0 (c - (b - a)) * rou q (c * m)) := by
    intro m hm a b
    simp only [hφ, if_pos hm]
    rw [inner_smul_left, inner_smul_right, check_inner ψ₁ ψ₂ hψ₁ hψ₂, if_pos rfl,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt (hp0 m)]
    push_cast
    ring
  refine ⟨ι₁ × ι₂, inferInstance, inferInstance, φ, Vm ψ₁ ψ₂, VhV ψ₁ ψ₂ hψ₁ hψ₂, ⟨hp0, hp1⟩,
    ?_, ?_, ?_⟩
  · -- symmetric PSCs
    intro m
    by_cases hm : 0 < p m
    · refine ⟨fun u => ?_, fun a b => ?_⟩
      · simp only [hφ, if_pos hm]
        rw [norm_smul, hnormr, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hm).ne']
      · show ⟪φ m a, φ m b⟫_ℂ = ⟪φ m 0, φ m (b - a)⟫_ℂ
        rw [hgram m hm, hgram m hm, sub_zero]
    · refine ⟨fun u => ?_, fun a b => ?_⟩
      · simp only [hφ, if_neg hm]
        simp
      · show ⟪φ m a, φ m b⟫_ℂ = ⟪φ m 0, φ m (b - a)⟫_ℂ
        simp only [hφ, if_neg hm]
  · -- eigen lists
    intro m hm k
    unfold eigenList gram
    simp_rw [hgram m hm 0, sub_zero]
    have e : ∀ d : ZMod q, 1 / ((p m : ℝ) : ℂ) * (1 / (q : ℂ) *
        ∑ c, gram ψ₁ 0 c * gram ψ₂ 0 (c - d) * rou q (c * m)) * rou q (d * k) =
        (1 / ((p m : ℝ) : ℂ)) * (1 / (q : ℂ)) *
          ∑ c, gram ψ₁ 0 c * gram ψ₂ 0 (c - d) * rou q (c * m) * rou q (d * k) := by
      intro d
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, double_sum ψ₁ ψ₂ lam₁ lam₂ hlam₁ hlam₂ m k]
    simp only [checkEigen, ← hpdef]
    have hpm : (p m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  · -- the conjugation
    intro l
    rw [check_decomp, Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [conj_kb_rect, V_X ψ₁ ψ₂ hψ₁ hψ₂, WithLp.toLp_ofLp]
    rw [heraldOut_eq p φ hp0]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [pureDM_eq_kb]
    unfold hv
    rw [← tensor_smul_left', ← hX]
