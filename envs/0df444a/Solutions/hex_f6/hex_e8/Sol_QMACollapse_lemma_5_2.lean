-- Prove2me | solution 1 for QMACollapse.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:53:06.184454+00:00
-- url     : https://prove2.me/submissions/416c2cd6-6ac9-477f-81e6-4e075db65cc8

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

open QMACollapse
namespace L52Aux

/-- the CNOT permutation -/
def cnotF {τ n L : ℕ} (w : Basis τ → Fin (L + 1) → Bool × Basis n) :
    Basis τ → Fin (L + 1) → Bool × Basis n :=
  fun t i => (xor (w t i).1 (decide (i ≠ 0) && (w t 0).1), (w t i).2)

lemma cnotF_invol {τ n L : ℕ} (w : Basis τ → Fin (L + 1) → Bool × Basis n) :
    cnotF (cnotF w) = w := by
  funext t i
  simp only [cnotF]
  have h0 : (decide ((0 : Fin (L + 1)) ≠ 0) && (w t 0).1) = false := by simp
  rw [h0, Bool.xor_false]
  ext
  · simp only; cases (w t i).1 <;> cases (decide (i ≠ 0) && (w t 0).1) <;> rfl
  · rfl

lemma act_cnot {τ n L : ℕ} (v : EuclideanSpace ℂ (Basis τ → Fin (L + 1) → Bool × Basis n))
    (y : Basis τ → Fin (L + 1) → Bool × Basis n) :
    (act (gluingCNOTs (τ := τ) (n := n) (L := L)) v) y = v (cnotF y) := by
  simp only [act, PiLp.toLp_apply, Matrix.mulVec, dotProduct, gluingCNOTs, Matrix.of_apply]
  rw [Finset.sum_eq_single (cnotF y)]
  · have hc : y = (fun t i => (xor ((cnotF y) t i).1 (decide (i ≠ 0) && ((cnotF y) t 0).1),
        ((cnotF y) t i).2)) := (cnotF_invol y).symm
    rw [if_pos hc]
    simp
  · intro w _ hw
    have : ¬ (y = (fun t i => (xor (w t i).1 (decide (i ≠ 0) && (w t 0).1), (w t i).2))) := by
      intro h
      apply hw
      have h' : y = cnotF w := h
      rw [h', cnotF_invol]
    rw [if_neg this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma prod_amp {L : ℕ} (P : Fin (L + 1) → Prop) [DecidablePred P] (κ : ℂ) :
    ∏ i, (if P i then κ else 0) = if (∀ i, P i) then κ ^ L * κ else 0 := by
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_imp_iff, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_succ]

lemma cnot_y {τ n L : ℕ} (e : Basis τ → Fin (L + 1) → Bool)
    (z : Basis τ → Bool × (Fin (L + 1) → Basis n)) (t : Basis τ) (i : Fin (L + 1)) :
    cnotF (fun t i => (if i = 0 then (z t).1 else e t i, (z t).2 i)) t i =
      ((if i = 0 then (z t).1 else xor (e t i) (z t).1), (z t).2 i) := by
  simp only [cnotF]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

lemma glue_eq (τ n L : ℕ) (a b : Fin (L + 1) → Basis τ → Basis n)
    (e : Basis τ → Fin (L + 1) → Bool) :
    glue e (clawsBeforeGluing a b) =
      (((Real.sqrt 2 : ℝ) : ℂ) ^ (L * 2 ^ τ))⁻¹ • gluedClaws a b e := by
  set κ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hκ
  ext z
  simp only [glue, PiLp.toLp_apply, act_cnot, clawsBeforeGluing, gluedClaws, PiLp.smul_apply,
    smul_eq_mul, cnot_y]
  have hκL : (((Real.sqrt 2 : ℝ) : ℂ) ^ (L * 2 ^ τ))⁻¹ = ∏ _t : Basis τ, κ ^ L := by
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, hκ, inv_pow]
    congr 2
    simp [Fintype.card_fun, Fintype.card_bool, mul_comm]
  rw [hκL, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  simp only [clawAmp]
  have hcond : (∀ i : Fin (L + 1),
      (z t).2 i = (if (if i = 0 then (z t).1 else xor (e t i) (z t).1) then b i t else a i t)) ↔
      (z t).2 = (if (z t).1 then (fun i => if i ≠ 0 ∧ e t i = true then a i t else b i t)
        else (fun i => if i ≠ 0 ∧ e t i = true then b i t else a i t)) := by
    constructor
    · intro h
      funext i
      rw [h i]
      by_cases hi : i = 0
      · subst hi; cases (z t).1 <;> simp
      · cases hz : (z t).1 <;> cases he : e t i <;> simp [hi, he]
    · intro h i
      rw [h]
      by_cases hi : i = 0
      · subst hi; cases (z t).1 <;> simp
      · cases hz : (z t).1 <;> cases he : e t i <;> simp [hi, he]
  rw [prod_amp]
  by_cases h1 : ∀ i : Fin (L + 1),
      (z t).2 i = (if (if i = 0 then (z t).1 else xor (e t i) (z t).1) then b i t else a i t)
  · rw [if_pos h1, if_pos (hcond.mp h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hcond.mpr h)), mul_zero]

namespace HPAux

/-- the real sign `(-1)^b` -/
def rs (b : Bool) : ℝ := if b then -1 else 1

lemma rs_xor (a b : Bool) : rs (xor a b) = rs a * rs b := by
  cases a <;> cases b <;> simp [rs]

lemma rs_inj {a b : Bool} (h : rs a = rs b) : a = b := by
  cases a <;> cases b <;> simp [rs] at h ⊢ <;> norm_num at h

lemma foldl_rs {α : Type*} (l : List α) (f : α → Bool) (acc : Bool) :
    rs (l.foldl (fun acc i => xor acc (f i)) acc) = rs acc * (l.map (fun i => rs (f i))).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, rs_xor]; ring

lemma rs_dot {n : ℕ} (a b : Basis n) : rs (dotF2 a b) = ∏ j, rs (a j && b j) := by
  unfold dotF2
  rw [foldl_rs, Fin.prod_univ_def]
  simp [rs]

lemma dot_append {p q : ℕ} (e : Basis (p + q)) (c : Basis p) (d : Basis q) :
    dotF2 e (Fin.append c d) = xor (dotF2 (fstPart e) c) (dotF2 (sndPart e) d) := by
  apply rs_inj
  rw [rs_xor, rs_dot, rs_dot, rs_dot, Fin.prod_univ_add]
  simp [fstPart, sndPart, Fin.append_left, Fin.append_right]

lemma dot_one (e c : Basis 1) : dotF2 e c = (e 0 && c 0) := by
  apply rs_inj
  rw [rs_dot, Fin.prod_univ_one]

/-- block decomposition -/
def blockEquiv (τ m : ℕ) : (Fin τ → Basis m) ≃ Basis (τ * m) where
  toFun := ofBlocks
  invFun z := fun i => blockOf z i
  left_inv f := by funext i j; simp [ofBlocks, blockOf]
  right_inv z := by
    funext w
    show z (finProdFinEquiv ((finProdFinEquiv.symm w).1, (finProdFinEquiv.symm w).2)) = z w
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

lemma blockOf_ofBlocks {τ m : ℕ} (f : Fin τ → Basis m) (i : Fin τ) : blockOf (ofBlocks f) i = f i :=
  congrFun ((blockEquiv τ m).left_inv f) i

lemma sum_blocks {τ m : ℕ} {M : Type*} [CommRing M] (F : Fin τ → Basis m → M) :
    ∑ z : Basis (τ * m), ∏ i, F i (blockOf z i) = ∏ i, ∑ e : Basis m, F i e := by
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (blockEquiv τ m).symm
  intro z
  rfl

lemma rs_dot_blocks {τ m : ℕ} (d z : Basis (τ * m)) :
    rs (dotF2 d z) = ∏ i, rs (dotF2 (blockOf d i) (blockOf z i)) := by
  rw [rs_dot]
  simp only [rs_dot]
  rw [← Fintype.prod_equiv finProdFinEquiv (fun ij : Fin τ × Fin m =>
    rs (d (finProdFinEquiv ij) && z (finProdFinEquiv ij))) _ (fun _ => rfl),
    Fintype.prod_prod_type]
  rfl

lemma rs_sq (a : Bool) : rs a ^ 2 = 1 := by cases a <;> simp [rs]

lemma u_ne_v {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) :
    blockState false x0 k0 ≠ blockState true x1 k1 := by
  intro h
  have := congrFun h (Fin.castAdd lam (Fin.castAdd n 0))
  simp [blockState, Fin.append_left] at this

lemma hp_eq {lam τ n : ℕ} (X : ClawRand lam τ n) (d : Basis (τ * blockLen lam n)) :
    hadamardProb (honestFirst X) d = ∏ i, ((1 / 2 : ℝ) ^ (blockLen lam n) *
      (1 + rs (dotF2 (blockOf d i) (blockState false (X.2.1 i false) (X.2.2 i false))) *
        rs (dotF2 (blockOf d i) (blockState true (X.2.1 i true) (X.2.2 i true))))) := by
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hc
  set u : Fin τ → Basis (blockLen lam n) := fun i =>
    blockState false (X.2.1 i false) (X.2.2 i false) with hu
  set v : Fin τ → Basis (blockLen lam n) := fun i =>
    blockState true (X.2.1 i true) (X.2.2 i true) with hv
  have huv : ∀ i, u i ≠ v i := fun i => u_ne_v _ _ _ _
  have hamp : ∑ z : Basis (τ * blockLen lam n),
      (if dotF2 d z then (-1 : ℂ) else 1) * c ^ (τ * blockLen lam n) * (honestFirst X) z =
      c ^ (τ * blockLen lam n) * ∏ i, (c * ((rs (dotF2 (blockOf d i) (u i)) : ℂ) +
        (rs (dotF2 (blockOf d i) (v i)) : ℂ))) := by
    have h1 : ∀ z : Basis (τ * blockLen lam n),
        (if dotF2 d z then (-1 : ℂ) else 1) * c ^ (τ * blockLen lam n) * (honestFirst X) z =
        c ^ (τ * blockLen lam n) * ∏ i, ((rs (dotF2 (blockOf d i) (blockOf z i)) : ℂ) *
          ((if blockOf z i = u i then c else 0) + (if blockOf z i = v i then c else 0))) := by
      intro z
      have hs : (if dotF2 d z then (-1 : ℂ) else 1) = ((rs (dotF2 d z) : ℝ) : ℂ) := by
        unfold rs; split_ifs <;> simp
      rw [hs, rs_dot_blocks, Complex.ofReal_prod, Finset.prod_mul_distrib]
      simp only [honestFirst, PiLp.toLp_apply, hu, hv, hc]
      ring
    rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Finset.mul_sum,
      sum_blocks (fun i e => (rs (dotF2 (blockOf d i) e) : ℂ) *
        ((if e = u i then c else 0) + (if e = v i then c else 0)))]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  unfold hadamardProb
  rw [hamp, norm_mul, norm_pow, norm_prod]
  simp only [norm_mul]
  have hcn : ‖c‖ = (Real.sqrt 2)⁻¹ := by
    rw [hc, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hr : ∀ a b : Bool, ‖(rs a : ℂ) + (rs b : ℂ)‖ = |rs a + rs b| := by
    intro a b; rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  simp only [hcn, hr]
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, ← Finset.prod_pow, ← pow_mul, mul_comm (τ * blockLen lam n) 2, pow_mul, h2,
    pow_mul']
  rw [show ((1 / 2 : ℝ) ^ blockLen lam n) ^ τ = ∏ _i : Fin τ, (1 / 2 : ℝ) ^ blockLen lam n by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_pow, h2, sq_abs]
  have ha := rs_sq (dotF2 (blockOf d i) (u i))
  have hb := rs_sq (dotF2 (blockOf d i) (v i))
  show (1 / 2 : ℝ) ^ blockLen lam n * (1 / 2 * (rs (dotF2 (blockOf d i) (u i)) +
      rs (dotF2 (blockOf d i) (v i))) ^ 2) = (1 / 2 : ℝ) ^ blockLen lam n *
      (1 + rs (dotF2 (blockOf d i) (u i)) * rs (dotF2 (blockOf d i) (v i)))
  congr 1
  linear_combination (1 / 2 : ℝ) * ha + (1 / 2 : ℝ) * hb

lemma fst_append {p q : ℕ} (a : Basis p) (b : Basis q) : fstPart (Fin.append a b) = a := by
  funext i; simp [fstPart]
lemma snd_append {p q : ℕ} (a : Basis p) (b : Basis q) : sndPart (Fin.append a b) = b := by
  funext i; simp [sndPart]

lemma sum_append {p q : ℕ} (F : Basis (p + q) → ℝ) :
    ∑ e, F e = ∑ a : Basis p, ∑ b : Basis q, F (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv p q) _ _ (fun _ => rfl)).symm

lemma sum_basis1 (F : Basis 1 → ℝ) : ∑ b, F b = F (fun _ => false) + F (fun _ => true) := by
  have : (Finset.univ : Finset (Basis 1)) = {fun _ => false, fun _ => true} := by decide
  rw [this, Finset.sum_pair (by decide)]

lemma rs_block {lam n : ℕ} (b : Basis 1) (x y : Basis n) (κ k : Basis lam) (c : Bool) :
    rs (dotF2 (Fin.append (Fin.append b x) κ) (blockState c y k)) =
      rs (b 0 && c) * rs (dotF2 x y) * rs (dotF2 κ k) := by
  unfold blockState
  rw [dot_append, fst_append, snd_append, dot_append, fst_append, snd_append, dot_one, rs_xor,
    rs_xor]

/-- the Hadamard weight of one block -/
noncomputable def qb {lam n : ℕ} (u v : Basis (blockLen lam n)) (e : Basis (blockLen lam n)) : ℝ :=
  (1 / 2 : ℝ) ^ (blockLen lam n) * (1 + rs (dotF2 e u) * rs (dotF2 e v))

lemma qb_split {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) (x : Basis n) (κ : Basis lam) :
    qb (blockState false x0 k0) (blockState true x1 k1)
        (Fin.append (Fin.append (fun _ => false) x) κ) +
      qb (blockState false x0 k0) (blockState true x1 k1)
        (Fin.append (Fin.append (fun _ => true) x) κ) =
      2 * (1 / 2 : ℝ) ^ (blockLen lam n) := by
  unfold qb
  rw [rs_block, rs_block, rs_block, rs_block]
  have h1 : rs false = 1 := rfl
  have h2 : rs true = -1 := rfl
  simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, h1, h2]
  ring

lemma card_basis (k : ℕ) : (Fintype.card (Basis k) : ℝ) = 2 ^ k := by
  simp [Fintype.card_fun, Fintype.card_bool]

lemma block_sum_all {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) :
    ∑ e, qb (blockState false x0 k0) (blockState true x1 k1) e = 1 := by
  rw [sum_append]
  rw [sum_append (p := 1) (q := n) (fun p => ∑ κ : Basis lam,
    qb (blockState false x0 k0) (blockState true x1 k1) (Fin.append p κ)), sum_basis1]
  simp only [← Finset.sum_add_distrib, qb_split, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_basis]
  rw [show (1 / 2 : ℝ) ^ (blockLen lam n) = 1 / (2 ^ 1 * 2 ^ n * 2 ^ lam) by
    rw [_root_.one_div_pow, show blockLen lam n = 1 + n + lam from rfl, pow_add, pow_add]]
  field_simp

lemma block_sum_zero {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) :
    ∑ e, (if sndPart (fstPart e) = zeroBasis n then
      qb (blockState false x0 k0) (blockState true x1 k1) e else 0) = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [sum_append]
  rw [sum_append (p := 1) (q := n) (fun p => ∑ κ : Basis lam,
    (if sndPart (fstPart (Fin.append p κ)) = zeroBasis n then
      qb (blockState false x0 k0) (blockState true x1 k1) (Fin.append p κ) else 0)), sum_basis1]
  simp only [fst_append, snd_append]
  simp only [← Finset.sum_add_distrib, ite_add_ite, add_zero, qb_split, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_basis, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [show (1 / 2 : ℝ) ^ (blockLen lam n) = 1 / (2 ^ 1 * 2 ^ n * 2 ^ lam) by
    rw [_root_.one_div_pow, show blockLen lam n = 1 + n + lam from rfl, pow_add, pow_add],
    _root_.zpow_neg, zpow_natCast]
  field_simp

lemma rs_dot_bxor {n : ℕ} (a b c : Basis n) :
    rs (dotF2 a (bxor b c)) = rs (dotF2 a b) * rs (dotF2 a c) := by
  rw [rs_dot, rs_dot, rs_dot, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold bxor
  cases a j <;> cases b j <;> cases c j <;> simp [rs]

lemma valid_pair {lam n : ℕ} (x0 x1 x : Basis n) (k0 k1 κ : Basis lam) :
    (if (x ≠ zeroBasis n ∧ xor ((fun _ : Fin 1 => false) 0)
        (xor (dotF2 x (bxor x0 x1)) (dotF2 κ (bxor k0 k1))) = false) then
      qb (blockState false x0 k0) (blockState true x1 k1)
        (Fin.append (Fin.append (fun _ => false) x) κ) else 0) +
    (if (x ≠ zeroBasis n ∧ xor ((fun _ : Fin 1 => true) 0)
        (xor (dotF2 x (bxor x0 x1)) (dotF2 κ (bxor k0 k1))) = false) then
      qb (blockState false x0 k0) (blockState true x1 k1)
        (Fin.append (Fin.append (fun _ => true) x) κ) else 0) =
    if x ≠ zeroBasis n then 2 * (1 / 2 : ℝ) ^ (blockLen lam n) else 0 := by
  unfold qb
  rw [rs_block, rs_block, rs_block, rs_block]
  have e1 : rs (dotF2 x (bxor x0 x1)) = rs (dotF2 x x0) * rs (dotF2 x x1) := rs_dot_bxor _ _ _
  have e2 : rs (dotF2 κ (bxor k0 k1)) = rs (dotF2 κ k0) * rs (dotF2 κ k1) := rs_dot_bxor _ _ _
  have hdx : dotF2 x (bxor x0 x1) = xor (dotF2 x x0) (dotF2 x x1) := by
    apply rs_inj; rw [rs_xor]; exact e1
  have hdk : dotF2 κ (bxor k0 k1) = xor (dotF2 κ k0) (dotF2 κ k1) := by
    apply rs_inj; rw [rs_xor]; exact e2
  rw [hdx, hdk]
  by_cases hx : x = zeroBasis n
  · simp [hx]
  · simp only [ne_eq, hx, not_false_eq_true, true_and, if_true]
    cases dotF2 x x0 <;> cases dotF2 x x1 <;> cases dotF2 κ k0 <;> cases dotF2 κ k1 <;>
      simp [rs] <;> ring

lemma block_sum_valid {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) :
    ∑ e : Basis (blockLen lam n), (if (sndPart (fstPart e) ≠ zeroBasis n ∧
        xor (fstPart (fstPart e) 0) (xor (dotF2 (sndPart (fstPart e)) (bxor x0 x1))
          (dotF2 (sndPart e) (bxor k0 k1))) = false) then
      qb (blockState false x0 k0) (blockState true x1 k1) e else 0) = 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [sum_append]
  rw [sum_append (p := 1) (q := n) (fun p => ∑ κ : Basis lam,
    (if (sndPart (fstPart (Fin.append p κ)) ≠ zeroBasis n ∧
        xor (fstPart (fstPart (Fin.append p κ)) 0)
          (xor (dotF2 (sndPart (fstPart (Fin.append p κ))) (bxor x0 x1))
          (dotF2 (sndPart (Fin.append p κ)) (bxor k0 k1))) = false) then
      qb (blockState false x0 k0) (blockState true x1 k1) (Fin.append p κ) else 0)), sum_basis1]
  simp only [fst_append, snd_append]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  simp only [valid_pair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_basis]
  have hsplit : ∀ C : ℝ, ∑ x : Basis n, (2 : ℝ) ^ lam * (if x ≠ zeroBasis n then C else 0) =
      (2 : ℝ) ^ lam * ((2 : ℝ) ^ n * C - C) := by
    intro C
    rw [← Finset.mul_sum]
    congr 1
    have : ∀ x : Basis n, (if x ≠ zeroBasis n then C else 0) = C - (if x = zeroBasis n then C else 0) := by
      intro x; by_cases h : x = zeroBasis n <;> simp [h]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_basis, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsplit]
  rw [show (1 / 2 : ℝ) ^ (blockLen lam n) = 1 / (2 ^ 1 * 2 ^ n * 2 ^ lam) by
    rw [_root_.one_div_pow, show blockLen lam n = 1 + n + lam from rfl, pow_add, pow_add],
    _root_.zpow_neg, zpow_natCast]
  field_simp


lemma honestPass_eq {lam τ n : ℕ} (X : ClawRand lam τ n) :
    honestPassProb X = (1 - (2 : ℝ) ^ (-(n : ℤ))) ^ τ := by
  have hP : ∀ d : Basis (τ * blockLen lam n), hadamardProb (honestFirst X) d =
      ∏ i, qb (blockState false (X.2.1 i false) (X.2.2 i false))
        (blockState true (X.2.1 i true) (X.2.2 i true)) (blockOf d i) := by
    intro d; rw [hp_eq]; rfl
  have hfac : honestPassProb X = ∏ i : Fin τ, ∑ e : Basis (blockLen lam n),
      (if (sndPart (fstPart e) ≠ zeroBasis n ∧
        xor (fstPart (fstPart e) 0) (xor (dotF2 (sndPart (fstPart e))
          (bxor (X.2.1 i false) (X.2.1 i true)))
          (dotF2 (sndPart e) (bxor (X.2.2 i false) (X.2.2 i true)))) = false) then
        qb (blockState false (X.2.1 i false) (X.2.2 i false))
          (blockState true (X.2.1 i true) (X.2.2 i true)) e else 0) := by
    unfold honestPassProb
    rw [← sum_blocks]
    apply Finset.sum_congr rfl
    intro d _
    rw [hP]
    by_cases h : ClawValid X d
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      exact (if_pos (h i)).symm
    · rw [if_neg h]
      have : ∃ i, ¬ ((sndPart (fstPart (blockOf d i)) ≠ zeroBasis n ∧
        xor (fstPart (fstPart (blockOf d i)) 0) (xor (dotF2 (sndPart (fstPart (blockOf d i)))
          (bxor (X.2.1 i false) (X.2.1 i true)))
          (dotF2 (sndPart (blockOf d i)) (bxor (X.2.2 i false) (X.2.2 i true)))) = false)) := by
        by_contra hc
        push Not at hc
        exact h hc
      obtain ⟨i, hi⟩ := this
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [if_neg hi]
  rw [hfac]
  rw [Finset.prod_congr rfl (fun i _ => block_sum_valid (X.2.1 i false) (X.2.1 i true)
    (X.2.2 i false) (X.2.2 i true))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]


end HPAux

lemma abort_eq (lam τ n L : ℕ) :
    gluedHonestAbort lam τ n L = 1 - (1 - (2 : ℝ) ^ (-(n : ℤ))) ^ (τ * L) := by
  unfold gluedHonestAbort avg
  simp only [HPAux.honestPass_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Fintype.card (Fin L → ClawRand lam τ n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, pow_mul]

lemma abort_le (lam τ n L : ℕ) :
    gluedHonestAbort lam τ n L ≤ (L : ℝ) * τ * (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [abort_eq]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have h3 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have := one_add_mul_le_pow (a := -(2 : ℝ) ^ (-(n : ℤ))) (by linarith) (τ * L)
  have e : (1 : ℝ) + -(2 : ℝ) ^ (-(n : ℤ)) = 1 - (2 : ℝ) ^ (-(n : ℤ)) := by ring
  rw [e] at this
  push_cast at this
  nlinarith

lemma abort_nonneg (lam τ n L : ℕ) : 0 ≤ gluedHonestAbort lam τ n L := by
  rw [abort_eq]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have h3 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have : (1 - (2 : ℝ) ^ (-(n : ℤ))) ^ (τ * L) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

lemma poly_eval_le (P : Polynomial ℕ) (m : ℕ) (hm : 1 ≤ m) :
    P.eval m ≤ P.eval 1 * m ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by omega))

lemma abort_negl (τ : ℕ → ℕ) (hT : PolyBound (fun lam => 2 ^ τ lam)) :
    Negligible (fun lam => gluedHonestAbort lam (τ lam) lam lam) := by
  obtain ⟨P, hP⟩ := hT
  refine ⟨fun lam => abort_nonneg _ _ _ _, ?_⟩
  intro c hc
  set d := P.natDegree with hd
  set K : ℝ := ((P.eval 1 : ℕ) : ℝ) with hK
  set m := ⌈c⌉₊ with hm
  set k := d + 1 + m with hk
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hev : ∀ᶠ j : ℕ in Filter.atTop, (j : ℝ) ^ k / 2 ^ j < 1 / (K + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hl1 : 1 ≤ lam := le_of_max_le_right hlam
  have hlN : N ≤ lam := le_of_max_le_left hlam
  have hlamR : (1 : ℝ) ≤ lam := by exact_mod_cast hl1
  have hlam0 : (0 : ℝ) < lam := by linarith
  have h1 := abort_le lam (τ lam) lam lam
  have hτ : (τ lam : ℝ) ≤ K * (lam : ℝ) ^ d := by
    have a1 : τ lam ≤ 2 ^ τ lam := (Nat.lt_two_pow_self).le
    have a2 := hP lam
    have a3 := poly_eval_le P lam hl1
    have : τ lam ≤ P.eval 1 * lam ^ d := le_trans a1 (le_trans a2 a3)
    rw [hK]
    exact_mod_cast this
  have h2pos : (0 : ℝ) < 2 ^ lam := by positivity
  have hkb : K * (lam : ℝ) ^ k ≤ 2 ^ lam := by
    have := hN lam hlN
    rw [div_lt_div_iff₀ h2pos (by positivity)] at this
    nlinarith [pow_nonneg hlam0.le k]
  have hzpow : (2 : ℝ) ^ (-(lam : ℤ)) = 1 / 2 ^ lam := by
    rw [_root_.zpow_neg, zpow_natCast, one_div]
  have hrpow : (lam : ℝ) ^ (-(m : ℝ)) ≤ (lam : ℝ) ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hlamR (by linarith [Nat.le_ceil c])
  have hrpow2 : (lam : ℝ) ^ (-(m : ℝ)) = 1 / (lam : ℝ) ^ m := by
    rw [Real.rpow_neg hlam0.le, Real.rpow_natCast, one_div]
  have hlm : (0 : ℝ) < (lam : ℝ) ^ m := by positivity
  calc gluedHonestAbort lam (τ lam) lam lam ≤ (lam : ℝ) * τ lam * (2 : ℝ) ^ (-(lam : ℤ)) := h1
    _ ≤ (lam : ℝ) * (K * (lam : ℝ) ^ d) * (1 / 2 ^ lam) := by
        rw [hzpow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hτ hlam0.le
    _ ≤ 1 / (lam : ℝ) ^ m := by
        rw [le_div_iff₀ hlm]
        have e : (lam : ℝ) * (K * (lam : ℝ) ^ d) * (1 / 2 ^ lam) * (lam : ℝ) ^ m =
            K * (lam : ℝ) ^ k / 2 ^ lam := by
          rw [hk, pow_add, pow_add, pow_one]
          field_simp
        rw [e, div_le_one h2pos]
        exact hkb
    _ = (lam : ℝ) ^ (-(m : ℝ)) := hrpow2.symm
    _ ≤ (lam : ℝ) ^ (-c) := hrpow

end L52Aux

/-- **Lemma 5.2** (p. 19). When both parties are honest, except with negligible probability, at the
end of the glued protocol the server holds `⊗_t |ψ_{Y_{t,0}, Y_{t,1}}⟩` and the client holds
`{Y_{t,0}, Y_{t,1}}_t` (Eq. (8)). Stated as: (1) for all claws `y^{(i)}_{π_i(t),b}` (`a`, `b`) and all
measurement outcomes `e`, the `CNOT`s and measurements of step (iii) map `⊗_t ⊗_i` of the claws to
`2^{-L T/2} ⊗_t |ψ_{Y_{t,0}, Y_{t,1}}⟩` with `Y` of Eq. (8) (each outcome has probability
`2^{-L}` per `t`, and the client computes the same `Y` from the reported `e`); (2) the honest
abort probability is at most `L (log T) 2^{−n}` for `L` copies; (3) with `L = n = λ` copies and
`T = 2^τ = poly(λ)` it is negligible. -/
theorem solution :
    (∀ (τ n L : ℕ) (a b : Fin (L + 1) → Basis τ → Basis n) (e : Basis τ → Fin (L + 1) → Bool),
      glue e (clawsBeforeGluing a b) =
        (((Real.sqrt 2 : ℝ) : ℂ) ^ (L * 2 ^ τ))⁻¹ • gluedClaws a b e) ∧
    (∀ lam τ n L : ℕ, gluedHonestAbort lam τ n L ≤ (L : ℝ) * τ * (2 : ℝ) ^ (-(n : ℤ))) ∧
    (∀ τ : ℕ → ℕ, PolyBound (fun lam => 2 ^ τ lam) →
      Negligible fun lam => gluedHonestAbort lam (τ lam) lam lam) := by
  exact ⟨fun τ n L a b e => L52Aux.glue_eq τ n L a b e,
    fun lam τ n L => L52Aux.abort_le lam τ n L,
    fun τ hT => L52Aux.abort_negl τ hT⟩
