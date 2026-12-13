-- Prove2me | solution 1 for SqueezeSense.lemma_40
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:27:50.892299+00:00
-- url     : https://prove2.me/submissions/9590228f-b8bd-472c-9698-cdd5feffa9c1

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

def L40 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (c : ℕ) (_hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (_hpq : MatchingMarginals (T - c) p q)
    (B : TTree) (_hB : B.IsTTimeTree T) (l : List TOut), ediff (B.leafLaw (vz z) (htLaw p) l) (B.leafLaw (vz z) (htLaw q) l) ≤
      ENNReal.ofReal (l1Dist p q *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => T - c < hw s),
          B.walshProdHT (vz z) (extendBits s) 0 l)

end SqueezeSense

-- WalshLocal
section
namespace SqueezeSense

variable {t : ℕ}

theorem walshSign_product (x s : Fin t → Bool) :
    walshSign x s = ∏ i, if s i then sgn (x i) else 1 := by
  have he (i : Fin t) : (if s i then sgn (x i) else 1) = (if x i && s i then (-1 : ℝ) else 1) := by
    cases s i <;> simp [sgn]
  simp_rw [he]
  rw [← Finset.prod_filter, Finset.prod_const]
  change walshSign x s = (-1 : ℝ) ^ dotNat x s
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (dotNat x s) with h | h <;> simp [walshSign, dotOdd, h]

theorem walsh_cancel (s : Fin t → Bool) (hs : s ≠ zeroStr t) :
    ∑ x, walshSign x s = 0 := by
  simp_rw [walshSign_product]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i x => if s i then sgn x else 1)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : s i <;> simp [h, sgn, zeroStr] at hi ⊢

theorem walsh_zero (x : Fin t → Bool) : walshSign x (zeroStr t) = 1 := by
  simp [walshSign_product, zeroStr]

theorem parity_weighted_sum (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) (b : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x => dotOdd x s = b), f x) =
      ((∑ x, f x) + sgn b * (∑ x, walshSign x s * f x)) / 2 := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases b <;> cases h : dotOdd x s <;> simp [sgn, walshSign, h]

theorem parity_card_real (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    ((Finset.univ.filter (fun x => dotOdd x s = b)).card : ℝ) = 2 ^ t / 2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, walsh_cancel s hs, mul_zero,
    add_zero] using parity_weighted_sum (fun _ => 1) s b

theorem avgParityClass_eq {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    avgParityClass p s b y = avgAll (fun x => p x y) + sgn b * walsh p s y := by
  rw [avgParityClass, parity_card_real s hs b, parity_weighted_sum (fun x => p x y), walsh, avgAll, avgAll]
  ring

theorem sum_nonzero_walsh (g : (Fin t → Bool) → ℝ) :
    (∑ s, g s) = g (zeroStr t) + ∑ s ∈ nonzeroStrs t, g s := by
  classical
  have he : nonzeroStrs t = Finset.univ.erase (zeroStr t) := by ext; simp [nonzeroStrs]
  rw [he]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

theorem localF_eq_avgWalsh {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) :
    localF p y = avgAll (fun s => |walsh p s y|) := by
  have h0 : |walsh p (zeroStr t) y| = avgAll (fun x => p x y) := by
    simp only [walsh, walsh_zero, one_mul]
    exact abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hn i) (by positivity))
  have he (s : Fin t → Bool) (hs : s ∈ nonzeroStrs t) :
      1 / 2 * |avgParityClass p s true y - avgParityClass p s false y| = |walsh p s y| := by
    have hne := (Finset.mem_filter.mp hs).2
    rw [avgParityClass_eq p y s hne, avgParityClass_eq p y s hne]
    generalize walsh p s y = u
    generalize avgAll (fun x => p x y) = a
    rw [show a + sgn true * u - (a + sgn false * u) = (-2 : ℝ) * u by simp [sgn]; ring,
      abs_mul]
    norm_num
    ring
  have hsum := Finset.sum_congr (s₁ := nonzeroStrs t) rfl he
  unfold localF avgNonzeroR
  rw [hsum]
  conv_rhs => rw [avgAll, sum_nonzero_walsh, h0]
  by_cases ht : t = 0
  · subst t
    have hempty : nonzeroStrs 0 = ∅ := by
      ext s
      have he' : s = zeroStr 0 := funext fun i => Fin.elim0 i
      simp [nonzeroStrs, he']
    simp [hempty]
  · have hne : (2 : ℝ)^t - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) ht).ne'
    field_simp

end SqueezeSense
end

-- WalshFactor
section
namespace SqueezeSense
variable {a b t : ℕ}

noncomputable def walshCoeff (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) : ℝ :=
  avgAll fun x => walshSign x s * f x

noncomputable def walshAvg (f : (Fin t → Bool) → ℝ) : ℝ :=
  avgAll fun s => |walshCoeff f s|

theorem walshSign_append (x s : Fin a → Bool) (y r : Fin b → Bool) :
    walshSign (Fin.append x y) (Fin.append s r) = walshSign x s * walshSign y r := by
  simp only [walshSign_product]
  rw [Fin.prod_univ_add]
  simp

theorem avgAll_product (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) :
    avgAll f = avgAll g * avgAll h := by
  unfold avgAll
  rw [← Equiv.sum_comp (Fin.appendEquiv a b) f, Fintype.sum_prod_type]
  have h₁ (x : Fin a → Bool) (y : Fin b → Bool) : f (Fin.appendEquiv a b (x,y)) = g x * h y := he x y
  simp only [h₁, ← Finset.mul_sum, ← Finset.sum_mul, pow_add,
    div_mul_div_comm]

theorem walshCoeff_mul (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) (s : Fin a → Bool) (r : Fin b → Bool) :
    walshCoeff f (Fin.append s r) = walshCoeff g s * walshCoeff h r := by
  unfold walshCoeff
  apply avgAll_product
  intro x y
  rw [he, walshSign_append]
  ring

theorem walshAvg_mul (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) :
    walshAvg f = walshAvg g * walshAvg h := by
  unfold walshAvg
  apply avgAll_product
  intro s r
  rw [walshCoeff_mul f g h he, abs_mul]

theorem walshAvg_const_mul (c : ℝ) (hc : 0 ≤ c) (f : (Fin t → Bool) → ℝ) :
    walshAvg (fun x => c * f x) = c * walshAvg f := by
  have he (s : Fin t → Bool) : walshCoeff (fun x => c * f x) s = c * walshCoeff f s := by
    simp only [walshCoeff, avgAll, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
  simp only [walshAvg, avgAll, he, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_div_assoc]

theorem walshAvg_zero (t : ℕ) : walshAvg (fun _ : Fin t → Bool => 0) = 0 := by
  simp [walshAvg, walshCoeff, avgAll]

theorem walshAvg_leaf : walshAvg (fun _ : Fin 0 → Bool => 1) = 1 := by
  simp [walshAvg, walshCoeff, avgAll, walshSign_product]

theorem walshAvg_localF {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) : walshAvg (fun x => p x y) = localF p y :=
  (localF_eq_avgWalsh p y hn).symm

end SqueezeSense
end

-- HTAlgebra
section
namespace SqueezeSense.HTLeaf

variable {T : ℕ}

private lemma ortho (x y : Fin T → Bool) :
    ∑ s, walshSign x s * walshSign y s = if x = y then (2:ℝ)^T else 0 := by
  split
  next h =>
    subst y
    have h1 (s : Fin T → Bool) : walshSign x s * walshSign x s = 1 := by
      unfold walshSign
      split <;> norm_num
    simp [h1]
  next h =>
    simp_rw [walshSign_product, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin T => Bool) (fun i b =>
      (if b then sgn (x i) else 1) * (if b then sgn (y i) else 1))]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy, sgn] at hi ⊢

private lemma inv_walsh (f : (Fin T → Bool) → ℝ) (x : Fin T → Bool) :
    ∑ s, walshSign x s * walshCoeff f s = f x := by
  simp only [walshCoeff, avgAll, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div,
    ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ortho, ite_mul, zero_mul]
  simp

private lemma map_coeff {X Y : Type} [Fintype X] [Fintype Y]
    (p : PMF X) (g : X → Y) (f : Y → ℝ) :
    ∑ x, (p x).toReal * f (g x) = ∑ y, ((p.map g) y).toReal * f y := by
  classical
  have hv (y : Y) : ((p.map g) y).toReal = ∑ x, if y = g x then (p x).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    · intro x _
      split <;> simp [PMF.apply_ne_top]
  simp_rw [hv, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
  simp

private lemma coeff_cancels {k : ℕ} (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q)
    (s : Fin T → Bool) (hs : hw s ≤ k) :
    ∑ x, ((p x).toReal - (q x).toReal) * walshSign x s = 0 := by
  let S := (Finset.univ.filter fun i => s i)
  let g := fun x : Fin T → Bool => fun i : S => x i
  let f := fun y : S → Bool => ∏ i : S, sgn (y i)
  have hw' (x : Fin T → Bool) : walshSign x s = f (g x) := by
    rw [walshSign_product, ← Finset.prod_filter]
    exact (Finset.prod_attach S (fun i => sgn (x i))).symm
  have hm : p.map g = q.map g := h S hs
  simp_rw [hw', sub_mul, Finset.sum_sub_distrib, map_coeff p g f, hm, ← map_coeff q g f, sub_self]

theorem fourier_bound {k : ℕ} (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q)
    (f : (Fin T → Bool) → ℝ) :
    |(∑ x, (p x).toReal * f x) - (∑ x, (q x).toReal * f x)| ≤
      l1Dist p q * ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s),
        |walshCoeff f s| := by
  let c := fun s => ∑ x, ((p x).toReal - (q x).toReal) * walshSign x s
  have hex : (∑ x, (p x).toReal * f x) - (∑ x, (q x).toReal * f x) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s), c s * walshCoeff f s := by
    rw [Finset.sum_filter]
    have he (s : Fin T → Bool) :
        (if k < hw s then c s * walshCoeff f s else 0) = c s * walshCoeff f s := by
      split
      · rfl
      next hn => simp [c, coeff_cancels p q h s (not_lt.mp hn)]
    simp_rw [he, c, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T → Bool))) (f :=
      fun s x => ((p x).toReal - (q x).toReal) * walshSign x s * walshCoeff f s)]
    simp_rw [mul_assoc, ← Finset.mul_sum, inv_walsh, sub_mul, Finset.sum_sub_distrib]
  rw [hex, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
  unfold l1Dist
  apply Finset.sum_congr rfl
  intro x _
  rw [abs_mul]
  unfold walshSign
  split <;> simp

end SqueezeSense.HTLeaf
end

-- WalshTree
section
namespace SqueezeSense
open MeasureTheory

private theorem pwCoin (y : E2) : 0 ≤ coinDens y := by
  unfold coinDens
  split <;> norm_num

private theorem pwGauss (μ y : E2) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ g2 μ v y := by
  unfold g2
  positivity

private theorem pwUnit (U : UTree) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens v m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (pwCoin y) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (pwGauss _ y hv) (ih y ys)

theorem pwDens_nonneg (B : TTree) {v : ℝ} (hv : 0 ≤ v) (m : ℕ → ℝ) (t : ℕ) (l : List TOut) :
    0 ≤ B.dens v m t l := by
  induction B generalizing t l with
  | leaf => cases l <;> simp [TTree.dens]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => exact mul_nonneg (pwCoin y) (ih y _ _)
      | inr ys => simp [TTree.dens]
  | cond2 u a b next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => rw [TTree.dens]; exact mul_nonneg (pwGauss _ y hv) (ih y _ _)
      | inr ys => simp [TTree.dens]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens]
      | inr ys => exact mul_nonneg (pwUnit U hv _ ys) (ih ys _ _)

theorem pwDens_congr (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut)
    {m m' : ℕ → ℝ} (he : ∀ i, t ≤ i → m i = m' i) : B.dens v m t l = B.dens v m' t l := by
  induction B generalizing t l with
  | leaf => cases l <;> simp [TTree.dens]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => rw [TTree.dens,TTree.dens,ih y t l he]
      | inr ys => simp [TTree.dens]
  | cond2 u a b next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y =>
        rw [TTree.dens,TTree.dens,ih y (t+u) l (fun i hi => he i (by omega))]
        simp_rw [fun j : Fin u => he (t + j) (by omega)]
      | inr ys => simp [TTree.dens]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens]
      | inr ys =>
        rw [TTree.dens,TTree.dens,he t le_rfl,ih ys (t+1) l (fun i hi => he i (by omega))]

private def pwStream {n : ℕ} (t : ℕ) (x : Fin n → Bool) (i : ℕ) : ℝ :=
  bit (extendBits x (i-t))

private lemma pwHead {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool) (j : Fin u) :
    pwStream t (Fin.append x y) (t + j) = bit (x j) := by
  have hj : (j : ℕ) < u + n := by omega
  simp only [pwStream, extendBits, Nat.add_sub_cancel_left, dif_pos hj]
  change bit (Fin.append x y (Fin.castAdd n j)) = _
  simp

private lemma pwTail {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (i : ℕ) (hi : t+u ≤ i) :
    pwStream t (Fin.append x y) i = pwStream (t+u) y i := by
  unfold pwStream extendBits
  by_cases hj : i - (t+u) < n
  · rw [dif_pos (by omega : i-t < u+n), dif_pos hj]
    have he : (⟨i-t, by omega⟩ : Fin (u+n)) = Fin.natAdd u (⟨i-(t+u), hj⟩ : Fin n) :=
      Fin.ext (by simp; omega)
    rw [he, Fin.append_right]
  · rw [dif_neg (by omega : ¬ i-t < u+n), dif_neg hj]

private theorem pwLocal (B : TTree) {v : ℝ} (hv : 0 ≤ v) (t n : ℕ)
    (hB : B.Valid ((t+n : ℕ) : ℝ) (t+n) t) (l : List TOut) :
    walshAvg (fun x : Fin n → Bool => B.dens v (pwStream t x) t l) = B.fProd v l := by
  induction B generalizing t n l with
  | leaf =>
    rw [TTree.Valid] at hB
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp only [TTree.dens,TTree.fProd,walshAvg_leaf,walshAvg_zero]
  | coin next ih =>
    rw [TTree.Valid] at hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inl y =>
        simp only [TTree.dens,TTree.fProd]
        rw [walshAvg_const_mul _ (pwCoin y),ih y t n (hB y)]
      | inr ys => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
  | cond2 u a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨_, hu, _, _, hn⟩ := hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inr ys => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
      | inl y =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ n)
        have hb := hn y
        rw [← Nat.add_assoc] at hb
        rw [TTree.fProd, ← ih y (t+u) k hb l, ← walshAvg_localF (pParity v a b) y (fun _ => pwGauss _ _ hv)]
        apply walshAvg_mul
        intro x w
        rw [TTree.dens, pwDens_congr (next y) _ _ _ (pwTail t x w)]
        simp only [pParity, pwHead]
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hu, _, hn⟩ := hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inl y => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
      | inr ys =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        have hb := hn ys
        rw [← Nat.add_assoc] at hb
        rw [TTree.fProd, ← ih ys (t+1) k hb l, ← walshAvg_localF (pParityUnit v U) ys (fun _ => pwUnit U hv _ ys)]
        apply walshAvg_mul
        intro x w
        have he := pwHead t x w 0
        simp only [Fin.val_zero, Nat.add_zero] at he
        rw [TTree.dens, he, pwDens_congr (next ys) _ _ _ (pwTail t x w)]
        rfl

theorem walshAvg_dens {T : ℕ} (B : TTree) (hB : B.IsTTimeTree T) {v : ℝ} (hv : 0 ≤ v)
    (l : List TOut) :
    walshAvg (fun x : Fin T → Bool => B.dens v (extendBlock (bitsToReal x)) 0 l) =
      B.fProd v l := by
  have he (x : Fin T → Bool) : extendBlock (bitsToReal x) = pwStream 0 x := by
    funext i
    simp only [extendBlock,pwStream,extendBits,Nat.sub_zero]
    split <;> rfl
  simp_rw [he]
  exact pwLocal B hv 0 T (by simpa [TTree.IsTTimeTree] using hB) l

end SqueezeSense
end

-- HTAppend
section
open MeasureTheory
namespace SqueezeSense.HTLeaf

/-- Independence of the amplitude vectors before and after a split point. -/
lemma amp_append {m n : ℕ} (f : (Fin (m+n) → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ)
    (he : ∀ a b, f (Fin.append a b) = g a * h b) :
    (∫ a, f a ∂ampBox (m+n)) = (∫ a, g a ∂ampBox m) * ∫ b, h b ∂ampBox n := by
  let μ := (ampLaw : Measure ℝ)
  have hp := measurePreserving_arrowCongr' (fun _ : Fin m ⊕ Fin n => μ) (fun _ : Fin (m+n) => μ)
    finSumFinEquiv (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)
  have hs := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => μ)
  unfold ampBox
  rw [← hp.integral_comp' f, ← hs.integral_comp', ← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← he x.1 x.2]
  apply congrArg f
  funext i
  change ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm x)
    (finSumFinEquiv.symm i) = _
  cases i using Fin.addCases with
  | left i => simp; rfl
  | right i => simp; rfl

lemma amp_one (f : ℝ → ℝ) :
    (∫ b : Fin 1 → ℝ, f (b 0) ∂ampBox 1) = ∫ x, f x ∂(ampLaw : Measure ℝ) := by
  exact (measurePreserving_piUnique (fun _ : Fin 1 => (ampLaw : Measure ℝ))).integral_comp' f

end SqueezeSense.HTLeaf
end

-- HTFactor
section
namespace SqueezeSense.HTLeaf
open MeasureTheory

private def stream {n : ℕ} (t : ℕ) (x : Fin n → Bool) (β : Fin n → ℝ) (i : ℕ) : ℝ :=
  extendBlock (signedAmp (x,β)) (i-t)

private lemma head {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (a : Fin u → ℝ) (b : Fin n → ℝ) (j : Fin u) :
    stream t (Fin.append x y) (Fin.append a b) (t + j) = sgn (x j) * a j := by
  have hj : (j : ℕ) < u + n := by omega
  simp only [stream, extendBlock, Nat.add_sub_cancel_left, dif_pos hj]
  change sgn (Fin.append x y (Fin.castAdd n j)) * Fin.append a b (Fin.castAdd n j) = _
  simp

private lemma tail {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (a : Fin u → ℝ) (b : Fin n → ℝ) (i : ℕ) (hi : t+u ≤ i) :
    stream t (Fin.append x y) (Fin.append a b) i = stream (t+u) y b i := by
  unfold stream extendBlock
  by_cases hj : i - (t+u) < n
  · rw [dif_pos (by omega : i-t < u+n), dif_pos hj]
    have he : (⟨i-t, by omega⟩ : Fin (u+n)) = Fin.natAdd u (⟨i-(t+u), hj⟩ : Fin n) :=
      Fin.ext (by simp; omega)
    rw [he]
    simp only [signedAmp, Fin.append_right]
  · rw [dif_neg (by omega : ¬ i-t < u+n), dif_neg hj]

noncomputable def conditional {n : ℕ} (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut) (x : Fin n → Bool) : ℝ :=
  ∫ β, B.dens v (stream t x β) t l ∂ampBox n

lemma cond_split {u n : ℕ} (v : ℝ) (t : ℕ) (a b : Fin u → ℝ)
    (next : E2 → TTree) (o : E2) (l : List TOut)
    (x : Fin u → Bool) (y : Fin n → Bool) :
    conditional (.cond2 u a b next) v t (.inl o :: l) (Fin.append x y) =
      pHT v a b x o * conditional (next o) v (t+u) l y := by
  unfold conditional pHT
  apply amp_append
  intro β γ
  rw [TTree.dens, pwDens_congr (next o) _ _ _ (tail t x y β γ)]
  simp_rw [head, mul_comm (a _) (sgn _ * _), mul_comm (b _) (sgn _ * _)]

lemma unit_split {n : ℕ} (v : ℝ) (t : ℕ) (U : UTree)
    (next : List E2 → TTree) (o : List E2) (l : List TOut)
    (x : Fin 1 → Bool) (y : Fin n → Bool) :
    conditional (.unit U next) v t (.inr o :: l) (Fin.append x y) =
      pHTUnit v U x o * conditional (next o) v (t+1) l y := by
  unfold conditional pHTUnit
  rw [← amp_one]
  apply amp_append
  intro β γ
  have he := head t x y β γ 0
  simp only [Fin.val_zero, Nat.add_zero] at he
  rw [TTree.dens, he, pwDens_congr (next o) _ _ _ (tail t x y β γ)]

lemma bits_split {u n : ℕ} (s : ℕ → Bool) (t : ℕ) :
    (fun i : Fin (u+n) => s (t+i)) = Fin.append (fun i : Fin u => s (t+i))
      (fun i : Fin n => s (t+u+i)) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp
  | right i => simp [Nat.add_assoc]

private lemma coin_coeff {n : ℕ} (v : ℝ) (t : ℕ) (next : E2 → TTree) (o : E2) (l : List TOut)
    (s : Fin n → Bool) :
    |walshCoeff (conditional (.coin next) v t (.inl o :: l)) s| =
      coinDens o * |walshCoeff (conditional (next o) v t l) s| := by
  have ho : 0 ≤ coinDens o := by unfold coinDens; split <;> norm_num
  simp only [walshCoeff, avgAll, conditional, TTree.dens, integral_const_mul,
    mul_left_comm _ (coinDens o), ← Finset.mul_sum, mul_div_assoc, abs_mul, abs_of_nonneg ho]

/-- For a fixed transcript its likelihood factors before and after each
measurement. The independence of the amplitude sub-vectors is used only at
that fixed transcript. -/
private theorem factor (B : TTree) (v : ℝ) (s : ℕ → Bool) (t n : ℕ)
    (hB : B.Valid ((t+n : ℕ) : ℝ) (t+n) t) (l : List TOut) :
    |walshCoeff (conditional B v t l) (fun i : Fin n => s (t+i))| =
      B.walshProdHT v s t l := by
  induction B generalizing t n l with
  | leaf =>
    rw [TTree.Valid] at hB
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll,
      walshSign_product,ampBox]
  | coin next ih =>
    rw [TTree.Valid] at hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inl y =>
        rw [TTree.walshProdHT,coin_coeff,ih y t n (hB y)]
      | inr ys => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
  | cond2 u a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨_, hu, _, _, hn⟩ := hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inr ys => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
      | inl y =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ n)
        have hb := hn y
        rw [← Nat.add_assoc] at hb
        rw [bits_split, walshCoeff_mul _ (fun x => pHT v a b x y)
          (conditional (next y) v (t+u) l) (cond_split v t a b next y l),
          abs_mul, ih y (t+u) k hb, TTree.walshProdHT]
        rfl
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hu, _, hn⟩ := hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
      | inr ys =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        have hb := hn ys
        rw [← Nat.add_assoc] at hb
        rw [bits_split, walshCoeff_mul _ (fun x => pHTUnit v U x ys)
          (conditional (next ys) v (t+1) l) (unit_split v t U next ys l),
          abs_mul, ih ys (t+1) k hb, TTree.walshProdHT]
        simp only [Fin.val_eq_zero, Nat.add_zero]
        rfl

theorem factor_start {T : ℕ} (B : TTree) (v : ℝ) (s : Fin T → Bool) (hB : B.IsTTimeTree T)
    (l : List TOut) : |walshCoeff (conditional B v 0 l) s| =
      B.walshProdHT v (extendBits s) 0 l := by
  have hh := factor B v (extendBits s) 0 T (by simpa [TTree.IsTTimeTree] using hB) l
  rw [show (fun i : Fin T => extendBits s (0+i)) = s by ext; simp [extendBits]] at hh
  exact hh
end SqueezeSense.HTLeaf
end

-- UnitOverlap
section
namespace SqueezeSense
open MeasureTheory

private lemma unit_gauss_product (z r s a b : ℝ) (y : E2) :
    g2 (vec2 (r*a) (r*b)) (vz z) y * g2 (vec2 (s*a) (s*b)) (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * (r-s)^2 * (a^2+b^2)) *
        (g2 (vec2 (((r+s)/2)*a) (((r+s)/2)*b)) (vz z) y)^2 := by
  have hn (x : ℝ) : ‖y - vec2 (x*a) (x*b)‖ ^ 2 = (y 0 - x*a)^2 + (y 1 - x*b)^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vec2, Real.norm_eq_abs]
  have he (x : ℝ) : -(‖y - vec2 (x*a) (x*b)‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ((y 0 - x*a)^2 + (y 1 - x*b)^2) := by
    rw [hn, vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  ring

theorem unit_dens_nonneg (z : ℝ) (U : UTree) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens (vz z) m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      exact mul_nonneg (by unfold coinDens; split <;> norm_num) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (by unfold g2 vz; positivity) (ih y ys)

theorem unit_dens_continuous (v : ℝ) (U : UTree) (ys : List E2) :
    Continuous (fun m => U.dens v m ys) := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens, continuous_const]
  | coin next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys => exact continuous_const.mul (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys =>
      have hm : Continuous (fun m : ℝ => vec2 (m*a) (m*b)) := by
        unfold vec2
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (f := fun m : ℝ => ![m*a,m*b]) ?_
        apply continuous_pi
        intro i
        fin_cases i <;> simp <;> fun_prop
      simp only [UTree.dens, g2]
      exact (continuous_const.mul
        ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)).mul (ih y ys)

/-- A transcript-wise overlap estimate, even for nonmeasurable policies.
Over a unit interval, the sum of squared observation lengths is at most one. -/
theorem unit_dens_pair (z r s M : ℝ) (hM : (r-s)^2 ≤ M) (U : UTree)
    (t : ℝ) (ht : 0 ≤ t) (hU : U.Valid 1 1 t) (ys : List E2) :
    Real.exp (-(5 / 2) * z^2 * M * (1-t)) * (U.dens (vz z) ((r+s)/2) ys)^2 ≤
      U.dens (vz z) r ys * U.dens (vz z) s ys := by
  induction U generalizing t ys with
  | leaf =>
    rw [UTree.Valid] at hU
    cases ys <;> simp [UTree.dens, hU]
  | coin next ih =>
    rw [UTree.Valid] at hU
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      simp only [UTree.dens, mul_pow]
      rw [mul_mul_mul_comm (coinDens y), ← pow_two, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih y t ht (hU y) ys) (sq_nonneg _)
  | exp d a b next ih =>
    rw [UTree.Valid] at hU
    obtain ⟨hd, htd, hab, _, hN⟩ := hU
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      have h₁ : a^2 + b^2 ≤ d := ((Real.sqrt_le_iff.mp hab).2).trans (by nlinarith)
      have h₂ := mul_le_mul hM h₁ (by positivity) ((sq_nonneg _).trans hM)
      have he :
          Real.exp (-(5/2) * z^2 * M * (1-t)) ≤
            Real.exp (-(5/2) * z^2 * (r-s)^2 * (a^2+b^2)) *
            Real.exp (-(5/2) * z^2 * M * (1-(t+d))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg z)]
      simp only [UTree.dens, mul_pow]
      rw [mul_mul_mul_comm (g2 _ _ _), unit_gauss_product]
      refine (mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (ih y (t+d) (by linarith) (hN y) ys)
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

end SqueezeSense
end

-- HTLeaf
section
open MeasureTheory
namespace SqueezeSense

namespace HTLeaf

/-- For a fixed transcript, the protocol choices are fixed. Continuity in the
input coefficients is enough to integrate this single-transcript density. -/
theorem continuous_dens (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut) :
    Continuous (fun m => B.dens v m t l) := by
  induction B generalizing t l with
  | leaf => cases l <;> exact continuous_const
  | coin next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inl o => exact continuous_const.mul (ih o t l)
      | inr _ => exact continuous_const
  | cond2 u a b next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inr _ => exact continuous_const
      | inl o =>
        have hm : Continuous (fun m : ℕ → ℝ =>
            vec2 (∑ j, a j * m (t+j)) (∑ j, b j * m (t+j))) := by
          unfold vec2
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
            (f := fun m : ℕ → ℝ => ![∑ j, a j * m (t+j), ∑ j, b j * m (t+j)]) ?_
          apply continuous_pi
          intro i
          fin_cases i <;> simp <;> fun_prop
        simp only [TTree.dens, g2]
        exact (continuous_const.mul
          ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)).mul (ih o (t+u) l)
  | unit U next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inl _ => exact continuous_const
      | inr o =>
        exact ((unit_dens_continuous v U o).comp (continuous_apply t)).mul (ih o (t+1) l)

variable {T : ℕ}

private lemma integrable_amp {f : (Fin T → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (ampBox T) := by
  let s : Fin T → Set ℝ := fun _ => Set.Icc (1/2 : ℝ) (3/2)
  have he : ampBox T = (Measure.pi fun _ : Fin T => (volume : Measure ℝ)).restrict
      (Set.univ.pi s) := (Measure.restrict_pi_pi _ _).symm
  rw [he]
  exact ContinuousOn.integrableOn_compact (isCompact_univ_pi (s := s) fun _ => isCompact_Icc)
    hf.continuousOn

lemma coeff_expansion (B : TTree) {v : ℝ} (hv : 0 ≤ v) (p : PMF (Fin T → Bool))
    (l : List TOut) :
    B.leafLaw v (htLaw p) l =
      ENNReal.ofReal (∑ x, (p x).toReal * conditional B v 0 l x) := by
  let f := fun m : Fin T → ℝ => B.dens v (extendBlock m) 0 l
  have hc : Continuous f := by
    apply (continuous_dens B v 0 l).comp (f := extendBlock)
    apply continuous_pi
    intro i
    unfold extendBlock
    by_cases hi : i < T
    · simp only [dif_pos hi]; exact continuous_apply _
    · simp only [dif_neg hi]; exact continuous_const
  have hp (x : Fin T → Bool) (β : Fin T → ℝ) : 0 ≤ f (signedAmp (x,β)) :=
    pwDens_nonneg B hv _ _ _
  have he (x : Fin T → Bool) :
      conditional B v 0 l x = ∫ β, f (signedAmp (x,β)) ∂ampBox T := by
    rfl
  have hn (x : Fin T → Bool) : 0 ≤ conditional B v 0 l x := by
    rw [he]
    exact integral_nonneg (hp x)
  let : IsProbabilityMeasure (ampBox T) := by unfold ampBox; infer_instance
  change (∫⁻ m, ENNReal.ofReal (f m) ∂((p.toMeasure.prod (ampBox T)).map signedAmp)) = _
  rw [lintegral_map hc.measurable.ennreal_ofReal measurable_signedAmp,
    lintegral_prod (fun a => ENNReal.ofReal (f (signedAmp a))) (hc.measurable.ennreal_ofReal.comp measurable_signedAmp).aemeasurable,
    lintegral_fintype, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (hn x))]
  apply Finset.sum_congr rfl
  intro x _
  have hi : Integrable (fun β => f (signedAmp (x,β))) (ampBox T) := by
    apply integrable_amp
    apply hc.comp (f := fun β => signedAmp (x,β))
    apply continuous_pi
    intro i
    unfold signedAmp
    fun_prop
  rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _), mul_comm, he,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hp x))]

private lemma ediff_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ediff (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  unfold ediff
  rcases le_total a b with h|h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add,
      ← ENNReal.ofReal_sub _ ha, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero,
      ← ENNReal.ofReal_sub _ hb, abs_of_nonneg (sub_nonneg.mpr h)]

theorem leaf_fourier_bound {k : ℕ} (B : TTree) (hB : B.IsTTimeTree T) {v : ℝ} (hv : 0 ≤ v)
    (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q) (l : List TOut) :
    ediff (B.leafLaw v (htLaw p) l) (B.leafLaw v (htLaw q) l) ≤
      ENNReal.ofReal (l1Dist p q *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s),
          B.walshProdHT v (extendBits s) 0 l) := by
  have hnn (r : PMF (Fin T → Bool)) : 0 ≤ ∑ x, (r x).toReal * conditional B v 0 l x :=
    Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (integral_nonneg fun _ => pwDens_nonneg _ hv _ _ _)
  rw [coeff_expansion B hv, coeff_expansion B hv, ediff_real (hnn p) (hnn q)]
  apply ENNReal.ofReal_le_ofReal
  have hh := fourier_bound p q h (conditional B v 0 l)
  simp_rw [fun s => factor_start B v s hB l] at hh
  exact hh

end HTLeaf

theorem ht_leaf : L40 := by
  intro T _ z _ c _ p q hpq B hB l
  exact HTLeaf.leaf_fourier_bound B hB (by unfold vz; positivity) p q hpq l

end SqueezeSense
end


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (hpq : MatchingMarginals (T - c) p q)
    (B : TTree) (hB : B.IsTTimeTree T) (l : List TOut) :
    ediff (B.leafLaw (vz z) (htLaw p) l) (B.leafLaw (vz z) (htLaw q) l) ≤
      ENNReal.ofReal (l1Dist p q *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => T - c < hw s),
          B.walshProdHT (vz z) (extendBits s) 0 l) := by
  exact (ht_leaf) T hT z hz c hc p q hpq B hB l
