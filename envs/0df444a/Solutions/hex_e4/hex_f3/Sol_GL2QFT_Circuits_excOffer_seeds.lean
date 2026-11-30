-- Prove2me | solution 1 for GL2QFT.Circuits.excOffer_seeds
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T04:05:20.736809+00:00
-- url     : https://prove2.me/submissions/633cfc32-b14e-4079-a199-511d9be0175d

import Theorems.hex_37.hex_d0.Thm_GL2QFT_Circuits_excOffer_coinGates
import Theorems.hex_b5.hex_6f.Thm_GL2QFT_Circuits_excOffer_seedLayout
/-! Identify the explicit integer-coefficient rotation entries with their
exceptional target weights on every channel and both coin legs. -/
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
namespace OfferBounds
lemma count_bounds (D : FieldData) (hd : 2<D.q) :
    0<rankCount D ∧ rankCount D≤D.q-2 ∧ D.q/2≤rankCount D := by
  have h0 : D.q-2≠0 := by omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) (D.q-2)
  rw [pow_succ] at h2
  simp only [rankCount,rankBits,Nat.log2_eq_log_two]
  exact ⟨by positivity,h1,by omega⟩
end OfferBounds
end
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
open scoped Matrix
namespace CoinReal

lemma coeff_bound (q L : ℕ) (hq : 2<q) (hL : L≤q-2) (k : ℕ) :
    0<coeffB q k ∧ 8*coeffA q L k≤5*coeffB q k := by
  have h : q-1+1=q := by omega
  have h' : q-2+2=q := by omega
  have hmin : 2≤q-1 := by omega
  have hs : 8*q*q ≤ 5*((q-1)*(q-1)*(q+1)) := by
    zify [show 1≤q by omega]
    nlinarith [mul_nonneg (sq_nonneg ((q:ℤ)-3)) (by omega : 0≤(q:ℤ)-3)]
  have hp : L*q ≤ (q-1)*(q-1) := by
    have ht := Nat.mul_le_mul_right q hL
    zify [show 1≤q by omega,show 2≤q by omega] at ht ⊢; nlinarith
  have hc : L*q ≤ q*q-1 := by
    have ht := Nat.mul_le_mul_right q hL
    zify [show 2≤q by omega,show 1≤q*q by nlinarith] at ht ⊢; nlinarith
  have hsquare : 1<q*q := by nlinarith
  unfold coeffB coeffA; split_ifs <;> (constructor <;> first | omega | nlinarith)

lemma signed_nonneg {q A B : ℕ} (hq : 2<q) (hB : 0<B) (hab : 8*A≤5*B) (neg t : Bool) :
    0 ≤ signedRatio q A (legBase A B t) B neg := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hh := Real.sq_sqrt (show (0:ℝ)≤q by positivity)
  have hh' := Real.sqrt_nonneg (q:ℝ)
  have hs : 5/3≤Real.sqrt (q:ℝ) := by nlinarith
  have hpos : 0<Real.sqrt (q:ℝ) := by linarith
  have h8 : 8*(A:ℝ)≤5*(B:ℝ) := by exact_mod_cast hab
  have hAB : A≤B := by omega
  have hA : (0:ℝ)≤A := by positivity
  have hlim : (A:ℝ)/Real.sqrt q ≤ (3/5)*(A:ℝ) := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hs hA]
  have hleg : (A:ℝ)/Real.sqrt q≤(legBase A B t:ℝ) := by
    cases t <;> simp only [legBase,Bool.false_eq_true,if_false,if_true,Nat.cast_sub hAB] <;> linarith
  unfold signedRatio; apply div_nonneg _ (by positivity)
  cases neg <;> simp only [Bool.false_eq_true,if_false,if_true]
  · positivity
  · linarith

lemma complementary {q A B : ℕ} (hAB : A≤B) (hB : 0<B) (n : Bool) :
    signedRatio q A (legBase A B false) B n + signedRatio q A (legBase A B true) B (!n)=1 := by
  have hb : (B:ℝ)≠0 := by positivity
  cases n <;> simp only [signedRatio,legBase,Bool.false_eq_true,if_false,if_true,
    Bool.not_true,Bool.not_false,Nat.cast_sub hAB] <;> field_simp <;> ring

lemma leg_sq (D : FieldData) (hd : 2<D.q) (k : Fin 5) (neg t : Bool) :
    (leg D k neg t)^2 =
      signedRatio D.q (coeffA D.q (rankCount D) k.val)
        (legBase (coeffA D.q (rankCount D) k.val) (coeffB D.q k.val) t)
        (coeffB D.q k.val) (neg ^^ decide (k.val=0) ^^ t) := by
  have h := coeff_bound _ _ hd (OfferBounds.count_bounds D hd).2.1 k.val
  exact Real.sq_sqrt (signed_nonneg hd h.1 h.2 _ _)

lemma unit_circle (D : FieldData) (hd : 2<D.q) (k : Fin 5) (neg : Bool) :
    (leg D k neg false)^2+(leg D k neg true)^2=1 := by
  have h := coeff_bound _ _ hd (OfferBounds.count_bounds D hd).2.1 k.val
  have ho := h.2
  rw [leg_sq D hd,leg_sq D hd]
  simpa only [Bool.xor_false,Bool.xor_true] using complementary (by omega : coeffA D.q (rankCount D) k.val≤coeffB D.q k.val) h.1 (neg ^^ decide (k.val=0)) (q := D.q)

def bitVectors : Bool ≃ Qubits 1 where
  toFun b := fun _ => b
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := funext fun i => congrArg u (Subsingleton.elim 0 i)

lemma unitary (D : FieldData) (hd : 2<D.q) (k : Fin 5) (neg : Bool) :
    coinGate D k neg ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  have hh : (leg D k neg false:ℂ)^2+(leg D k neg true:ℂ)^2=1 := by exact_mod_cast unit_circle D hd k neg
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply,←bitVectors.sum_comp,Fintype.sum_bool,Matrix.one_apply]
  have heq : i=j ↔ i 0=j 0 := ⟨fun h => congrFun h 0,fun h => funext fun k => by rw [Subsingleton.elim k 0]; exact h⟩
  rw [if_congr heq rfl rfl]
  cases hi : i 0 <;> cases hj : j 0 <;>
    simp [coinGate,Matrix.conjTranspose_apply,bitVectors,hi,hj,Complex.star_def] <;>
    first | linear_combination hh | ring

end CoinReal
end

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
namespace OfferBounds
lemma sign_bounds (D : FieldData) (n : ℕ) : signBit D n=1 ∨ signBit D n= -1 := by
  unfold signBit
  split_ifs
  · exact Or.inl rfl
  · induction n with
    | zero => simp
    | succ n ih => rcases ih with h|h <;> simp [pow_succ,h]

lemma weights_bounded (D : FieldData) (hd : 2<D.q) (α : D.Lab) :
    (posWeight D α)^2≤4/5 ∧ posWeight D α≤1 ∧ detWeight D α≤1 := by
  have hq : (3:ℝ)≤D.q := by exact_mod_cast hd
  have hsq := Real.sq_sqrt (show (0:ℝ)≤D.q by positivity)
  have hge := Real.sqrt_nonneg (D.q:ℝ)
  have hs : 5/3≤Real.sqrt (D.q:ℝ) := by nlinarith
  have hpos : 0<Real.sqrt (D.q:ℝ) := by linarith
  have hu : signBit D α.val / Real.sqrt (D.q:ℝ) ≤ 3/5 := by
    apply (div_le_iff₀ hpos).mpr; rcases sign_bounds D α.val with h|h <;> rw [h] <;> linarith
  have hl : -(3/5) ≤ signBit D α.val / Real.sqrt (D.q:ℝ) := by
    apply (le_div_iff₀ hpos).mpr; rcases sign_bounds D α.val with h|h <;> rw [h] <;> linarith
  have hp := Real.sq_sqrt (show 0≤(1+signBit D α.val / Real.sqrt (D.q:ℝ))/2 by linarith)
  have hr := Real.sq_sqrt (show 0≤(1-signBit D α.val / Real.sqrt (D.q:ℝ))/2 by linarith)
  unfold posWeight detWeight
  exact ⟨by linarith,by nlinarith,by nlinarith⟩

lemma divisor_bounds {q p r : ℝ} (hq : 3≤q) (hp : 0≤p) (hs : p^2≤4/5)
    (hr : 0<r) (hroot : r^2=q+1) :
    Real.sqrt 2 * (p*q) ≤ (q-1)*r := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hh2 := Real.sqrt_nonneg (2:ℝ)
  have hpoly : 8/5*q^2≤(q-1)^2*(q+1) := by
    nlinarith [mul_nonneg (sq_nonneg (q-3)) (show 0≤q-3 by linarith)]
  have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg q)
  have h2 : (Real.sqrt 2 * (p*q))^2 ≤ ((q-1)*r)^2 := by
    rw [mul_pow,hh,mul_pow,mul_pow,hroot]; nlinarith
  nlinarith [mul_nonneg (show 0≤q-1 by linarith) hr.le]

lemma coin_bounds (D : FieldData) (hd : 2<D.q) (α : D.Lab) (h : Channel D) :
    0≤coin D α h ∧ coin D α h≤1 := by
  have hq : (3:ℝ)≤D.q := by exact_mod_cast hd
  have hqp : (0:ℝ)<D.q := by linarith
  have hm : 0<(D.q:ℝ)-1 := by linarith
  have hur : (0:ℝ)<(D.q:ℝ)+1 := by linarith
  have hc := count_bounds D hd
  have hL : (rankCount D:ℝ)≤(D.q:ℝ)-2 := by
    have hw : rankCount D+2≤D.q := by omega
    have hwR : (rankCount D:ℝ)+2≤D.q := by exact_mod_cast hw
    linarith
  have hLp : (0:ℝ)<rankCount D := by exact_mod_cast hc.1
  have ⟨hs,hu,hr⟩ := weights_bounded D hd α
  have hp : 0≤posWeight D α := Real.sqrt_nonneg _
  have hdr : 0≤detWeight D α := Real.sqrt_nonneg _
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hroot := Real.sq_sqrt hqp.le
  have hLroot := Real.sq_sqrt hLp.le
  have hrq := Real.sq_sqrt hur.le
  have hLr : 0<Real.sqrt (rankCount D:ℝ) := Real.sqrt_pos.2 hLp
  have hqr : 0<Real.sqrt (D.q:ℝ) := Real.sqrt_pos.2 hqp
  have hrplus : 0<Real.sqrt ((D.q:ℝ)+1) := Real.sqrt_pos.2 hur
  have hN : 0 < (D.q:ℝ)*((D.q:ℝ)^2-1) := mul_pos hqp (by nlinarith only [hq])
  have hNr : 0<Real.sqrt ((D.q:ℝ)*((D.q:ℝ)^2-1)) := Real.sqrt_pos.2 hN
  have hNs := Real.sq_sqrt hN.le
  have htwo : 0<Real.sqrt (2:ℝ) := by positivity
  have boundSt := divisor_bounds hq hp hs hrplus hrq
  have hPS : Real.sqrt (rankCount D:ℝ)*Real.sqrt (D.q:ℝ)≤(D.q:ℝ)-1 := by
    have hh : (Real.sqrt (rankCount D:ℝ)*Real.sqrt (D.q:ℝ))^2 ≤ ((D.q:ℝ)-1)^2 := by
      rw [mul_pow,hroot,hLroot]; nlinarith [mul_le_mul_of_nonneg_right hL hqp.le]
    nlinarith
  have hC : Real.sqrt (rankCount D:ℝ)*(D.q:ℝ) ≤ Real.sqrt ((D.q:ℝ)*((D.q:ℝ)^2-1)) := by
    have hh : (Real.sqrt (rankCount D:ℝ)*(D.q:ℝ))^2 ≤ (Real.sqrt ((D.q:ℝ)*((D.q:ℝ)^2-1)))^2 := by
      rw [mul_pow,hLroot,hNs]; nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (D.q:ℝ))]
    nlinarith
  rcases h with u|b|j|j
  · simpa [coin,prefixWeight,rowWeight] using And.intro hdr hr
  · cases b <;> simp only [coin,prefixWeight,rowWeight,Bool.false_eq_true,if_true,if_false,mul_one]
    all_goals constructor
    all_goals first | positivity | skip
    · field_simp [hm.ne',hrplus.ne',htwo.ne']
      nlinarith [mul_nonneg htwo.le (mul_nonneg hp (show 0≤(D.q:ℝ)-1 by linarith))]
    · field_simp [hm.ne',hrplus.ne',htwo.ne']
      nlinarith
  · simp only [coin,prefixWeight,rowWeight]
    constructor
    · positivity
    · field_simp [hm.ne',hqr.ne',hLr.ne']
      have hPP := mul_le_mul_of_nonneg_right hu (mul_nonneg hLr.le hqp.le)
      nlinarith [mul_le_mul_of_nonneg_right hPS hqr.le,congrArg (fun x : ℝ => Real.sqrt (rankCount D:ℝ)*x) hroot]
  · simp only [coin,prefixWeight,rowWeight]
    constructor
    · positivity
    · field_simp [hNr.ne',hLr.ne']
      nlinarith only [hC,mul_le_mul_of_nonneg_right hu (mul_nonneg hLr.le hqp.le)]
end OfferBounds
end
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers 
namespace CoinMatch

lemma sign_index (D : FieldData) (α : D.Lab) :
    signBit D α.val=if negIndex D α then -1 else 1 := by
  have he := Nat.mod_two_eq_zero_or_one D.q
  have ha := Nat.mod_two_eq_zero_or_one α.val
  have ep : (-1:ℝ)^α.val=(-1:ℝ)^(α.val%2) := by
    conv_lhs => rw [←Nat.mod_add_div α.val 2,pow_add,pow_mul]; norm_num
  rcases he with h|h <;> rcases ha with a|a <;> simp [signBit,negIndex,h,a,ep]

lemma pos_det_sq (D : FieldData) (hd : 2<D.q) (α : D.Lab) :
    (posWeight D α)^2=(1+signBit D α.val/Real.sqrt (D.q:ℝ))/2 ∧
    (detWeight D α)^2=(1-signBit D α.val/Real.sqrt (D.q:ℝ))/2 := by
  have hq : (3:ℝ)≤D.q := by exact_mod_cast hd
  have hs := Real.sq_sqrt (show (0:ℝ)≤D.q by positivity)
  have hr : 1≤Real.sqrt (D.q:ℝ) := by nlinarith [Real.sqrt_nonneg (D.q:ℝ)]
  have hp : 0<Real.sqrt (D.q:ℝ) := by linarith
  have h : -(1:ℝ)≤ signBit D α.val/Real.sqrt (D.q:ℝ) ∧ signBit D α.val/Real.sqrt (D.q:ℝ)≤1 := by
    rw [le_div_iff₀ hp,div_le_iff₀ hp]; rcases OfferBounds.sign_bounds D α.val with h|h <;> rw [h] <;> constructor <;> linarith
  exact ⟨Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)⟩

set_option maxHeartbeats 1200000 in
lemma first_sq (D : FieldData) (hd : 2<D.q) (α : D.Lab) (h : Channel D) :
    (leg D (kind D h) (negIndex D α) false)^2=(coin D α h)^2 := by
  let q : ℝ := D.q
  have hq : (3:ℝ)≤D.q := by exact_mod_cast hd
  have hq' : (0:ℝ)<D.q := by linarith
  have hL := (OfferBounds.count_bounds D hd).1
  have hqnat := D.one_lt_q
  have hqq : 1≤D.q*D.q := by nlinarith
  have hQ : (D.q:ℝ)^2-1≠0 := by nlinarith only [hq]
  have ha : (0:ℝ)<(D.q:ℝ)+1 := by linarith
  have hm : (D.q:ℝ)-1≠0 := by linarith
  have h2 : Real.sqrt (2:ℝ)≠0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hR : Real.sqrt (D.q:ℝ)≠0 := (Real.sqrt_pos.mpr hq').ne'
  have hR1 : Real.sqrt ((D.q:ℝ)+1)≠0 := (Real.sqrt_pos.mpr ha).ne'
  have hLC : Real.sqrt (rankCount D:ℝ)≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast hL)).ne'
  have hN : 0<(D.q:ℝ)*((D.q:ℝ)^2-1) := mul_pos hq' (by nlinarith only [hq])
  have hRN : Real.sqrt ((D.q:ℝ)*((D.q:ℝ)^2-1))≠0 := (Real.sqrt_pos.mpr hN).ne'
  have hh2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hhq := Real.sq_sqrt hq'.le
  have hhq1 := Real.sq_sqrt ha.le
  have hhl := Real.sq_sqrt (show (0:ℝ)≤rankCount D by positivity)
  have hhN := Real.sq_sqrt hN.le
  obtain ⟨hp,hr⟩ := pos_det_sq D hd α
  rw [CoinReal.leg_sq D hd]
  rcases h with ⟨⟩|t|j|j
  all_goals try cases t
  all_goals cases he : negIndex D α
  all_goals simp only [sign_index,he,Bool.false_eq_true,if_false,if_true] at hp hr
  all_goals norm_num [kind,tag,coeffA,coeffB,legBase,signedRatio,coin,rowWeight,prefixWeight,
    he,Nat.cast_sub hqnat.le,Nat.cast_sub hqq,Nat.cast_mul,Nat.cast_add,div_pow,mul_pow,inv_pow,
    hh2,hhq,hhq1,hhl,hhN,hp,hr,h2,hR,hR1,hLC,hRN] 
  all_goals field_simp [hm,h2,hR,hR1,hLC,hRN,hQ,hq'.ne',ha.ne'] <;> ring_nf
  all_goals simp only [inv_pow,Real.sq_sqrt (by nlinarith only [hq] : 0 ≤ -1+(D.q:ℝ)^2)]
  all_goals field_simp [show -1+(D.q:ℝ)^2≠0 by nlinarith only [hq]] <;> ring

lemma first (D : FieldData) (hd : 2<D.q) (α : D.Lab) (h : Channel D) :
    leg D (kind D h) (negIndex D α) false=coin D α h := by
  have he := first_sq D hd α h
  have h1 : 0 ≤ leg D (kind D h) (negIndex D α) false := Real.sqrt_nonneg _
  have h2 := (OfferBounds.coin_bounds D hd α h).1
  nlinarith

lemma second (D : FieldData) (hd : 2<D.q) (α : D.Lab) (h : Channel D) :
    leg D (kind D h) (negIndex D α) true=Real.sqrt (1-(coin D α h)^2) := by
  have he := CoinReal.unit_circle D hd (kind D h) (negIndex D α)
  rw [first D hd] at he
  have hh : 1-(coin D α h)^2=(leg D (kind D h) (negIndex D α) true)^2 := by linarith
  rw [hh]; exact (Real.sqrt_sq (show 0 ≤ leg D (kind D h) (negIndex D α) true from Real.sqrt_nonneg _)).symm

lemma prepares (b : Bool) (F : Offers.Family)
    (h : RotatedSeeds (fun k n D => coinGate D k n) b F) : PreparesSeeds b F := by
  intro D hd γ z; rw [h D hd γ z]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  cases t <;> simp [coinGate,amplitude,first D hd,second D hd]

end CoinMatch
end

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
theorem solution (b : Bool) :
    ∃ F : Offers.Family, Offers.Implements F ∧ Offers.Unitary F ∧ Offers.PreparesSeeds b F := by
  obtain ⟨F,hF,uF,h⟩ := excOffer_seedLayout (fun k n D => Offers.coinGate D k n)
    excOffer_coinGates (fun D hd k n => CoinReal.unitary D hd k n) b
  exact ⟨F,hF,uF,CoinMatch.prepares b F h⟩
