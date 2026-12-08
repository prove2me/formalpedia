-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_portable_threshold_guard_numerics
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T13:44:24.161768+00:00
-- url     : https://prove2.me/submissions/449a4f4a-bb68-4ac9-bcdf-b63e64b70d9e

import Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace
import Mathlib
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
import Definitions.hex_63.hex_04.Def_Section5Verified_HermiteConstantEnvelope

set_option linter.all false


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
open scoped Nat
set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem clip_bounds (a b x : ℤ) (hab : a ≤ b) :
    a ≤ clip a b x ∧ clip a b x ≤ b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem threshold_range (K q p : ℕ) (C : Constants) (k j : ℕ) :
    threshold K q p C k j < 2^p := by
  have H : 0 < scale p := by unfold scale; positivity
  have hz : 0 ≤ scale p-1 := by omega
  have h := clip_bounds 0 (scale p-1) ((scale p+raw K q p C k j)/2) hz
  have hlt : clip 0 (scale p-1) ((scale p+raw K q p C k j)/2) < scale p := by omega
  have Hnat : (scale p).toNat = 2^p := by
    have H' : scale p = ((2^p:ℕ):ℤ) := by unfold scale; push_cast; rfl
    rw [H',Int.toNat_natCast]
  unfold threshold
  rw [← Hnat]
  exact (Int.toNat_lt_toNat H).2 hlt

theorem scale_pos (p : ℕ) : 0 < scale p := by unfold scale; positivity

theorem decoded_encode_error (p : ℕ) (x : ℝ) :
    decode p (encode p x) ≤ x ∧ x-decode p (encode p x) < (scale p:ℝ)⁻¹ := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  let Q : ℝ := scale p
  let z : ℤ := encode p x
  have hl : (z:ℝ) ≤ Q*x := Int.floor_le _
  have hu : Q*x < (z:ℝ)+1 := Int.lt_floor_add_one _
  change (z:ℝ)/Q ≤ x ∧ x-(z:ℝ)/Q < Q⁻¹
  constructor
  · exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hl)
  · rw [← one_div]
    apply (lt_div_iff₀ hp).mpr
    calc
      _ = Q*x-z := by
        have hQ : Q ≠ 0 := hp.ne'
        rw [sub_mul,div_mul_cancel₀ _ hQ,mul_comm x Q]
      _ < 1 := by linarith

theorem decode_multiply_round (p : ℕ) (a b : ℤ) :
    decode p (multiply p a b) = decode p (encode p (decode p a*decode p b)) := by
  have hp := scale_pos p
  have hp' : (0:ℝ) < scale p := by exact_mod_cast hp
  unfold multiply encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)*((b:ℝ)/(scale p:ℝ))) =
      ((a*b:ℤ):ℝ)/(scale p:ℝ) := by
    push_cast
    field_simp [hp'.ne']
    <;> ring
  rw [E,Int.floor_div_cast_of_nonneg hp.le,Int.floor_intCast]

theorem decode_ratio_round (p : ℕ) (a b : ℤ) (hb : 0 < b) :
    decode p (ratio p a b) = decode p (encode p (decode p a/decode p b)) := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold ratio encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)/((b:ℝ)/(scale p:ℝ))) =
      ((a*scale p:ℤ):ℝ)/(b:ℝ) := by
    push_cast
    field_simp [hp.ne',hb'.ne']
    <;> ring
  rw [E,Int.floor_div_cast_of_nonneg hb.le,Int.floor_intCast]

theorem decode_div_const_round (p : ℕ) (a b : ℤ) (hb : 0 < b) :
    decode p (a/b) = decode p (encode p (decode p a/(b:ℝ))) := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)/(b:ℝ)) = (a:ℝ)/(b:ℝ) := by
    field_simp [hp.ne',hb'.ne']
  rw [E,Int.floor_div_cast_of_nonneg hb.le,Int.floor_intCast]

theorem decode_sqrt_error (p : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    decode p (squareRoot p a) ≤ Real.sqrt (decode p a) ∧
      Real.sqrt (decode p a)-decode p (squareRoot p a) < (scale p:ℝ)⁻¹ := by
  let Q : ℝ := scale p
  let N := a.toNat*(scale p).toNat
  let f := Nat.sqrt N
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast scale_pos p
  have hA : (0:ℝ) ≤ a := by exact_mod_cast ha
  have castA : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
  have castQ : ((scale p).toNat:ℝ) = Q := by
    dsimp [Q]
    exact_mod_cast Int.toNat_of_nonneg (scale_pos p).le
  have hN : (N:ℝ) = (a:ℝ)*Q := by dsimp only [N]; rw [Nat.cast_mul,castA,castQ]
  have h₀ : (f:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast (show f^2 ≤ N from Nat.sqrt_le' N)
  have h₁ : (N:ℝ) < ((f:ℝ)+1)^2 := by exact_mod_cast
    (show N < (f+1)^2 from Nat.lt_succ_sqrt' N)
  have H : (Real.sqrt ((a:ℝ)/Q)*Q)^2 = (N:ℝ) := by
    rw [mul_pow,Real.sq_sqrt (by positivity),hN]
    field_simp [hQ.ne']
  have F : (f:ℝ) ≤ Real.sqrt ((a:ℝ)/Q)*Q :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (h₀.trans_eq H.symm)
  have G : Real.sqrt ((a:ℝ)/Q)*Q < (f:ℝ)+1 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp (H.trans_lt h₁)
  change (f:ℝ)/Q ≤ Real.sqrt ((a:ℝ)/Q) ∧ Real.sqrt ((a:ℝ)/Q)-(f:ℝ)/Q < Q⁻¹
  refine ⟨(div_le_iff₀ hQ).mpr F,?_⟩
  rw [← one_div]
  apply (lt_div_iff₀ hQ).mpr
  calc
    _ = Real.sqrt ((a:ℝ)/Q)*Q-f := by field_simp [hQ.ne']
    _ < 1 := by linarith

theorem threshold_value_error (K q p : ℕ) (C : Constants) (k j : ℕ)
    (hp : 2 ≤ p) (x : ℝ) (hx : |x| ≤ 1/2)
    (hApprox : |decode p (raw K q p C k j)-x| ≤ 1/4) :
    |2*(threshold K q p C k j:ℝ)/(scale p:ℝ)-1-x| ≤
      |decode p (raw K q p C k j)-x|+2/(scale p:ℝ) := by
  let Q : ℤ := scale p
  let A : ℤ := raw K q p C k j
  let b : ℤ := (Q+A)/2
  have hQ : 4 ≤ Q := by
    change (2:ℤ)^2 ≤ (2:ℤ)^p
    exact pow_le_pow_right₀ (by norm_num) hp
  have hQ' : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hD₀ : (-3/4:ℝ) ≤ decode p A := by
    have H := (abs_le.mp hApprox).1
    have Hv := (abs_le.mp hx).1
    linarith
  have hD₁ : decode p A ≤ (3/4:ℝ) := by
    have H := (abs_le.mp hApprox).2
    have Hv := (abs_le.mp hx).2
    linarith
  change (-3/4:ℝ) ≤ (A:ℝ)/(Q:ℝ) at hD₀
  change (A:ℝ)/(Q:ℝ) ≤ (3/4:ℝ) at hD₁
  rw [le_div_iff₀ hQ'] at hD₀
  rw [div_le_iff₀ hQ'] at hD₁
  have h₀ : 0 ≤ Q+A := by exact_mod_cast (show (0:ℝ) ≤ (Q:ℝ)+(A:ℝ) by linarith)
  have h₁ : Q+A < 2*Q := by exact_mod_cast (show (Q:ℝ)+(A:ℝ) < 2*(Q:ℝ) by linarith)
  have hb₀ : 0 ≤ b := by dsimp [b]; omega
  have hb₁ : b ≤ Q-1 := by dsimp [b]; omega
  have e : (threshold K q p C k j:ℝ) = (b:ℝ) := by
    change ((clip 0 (Q-1) b).toNat:ℝ) = (b:ℝ)
    rw [show clip 0 (Q-1) b = b from by simp [clip,min_eq_right hb₁,max_eq_right hb₀]]
    exact_mod_cast Int.toNat_of_nonneg hb₀
  have hr₀ : (b:ℝ)*2 ≤ (Q:ℝ)+(A:ℝ) := by
    exact_mod_cast (show b*2 ≤ Q+A by dsimp [b]; omega)
  have hr₁ : (Q:ℝ)+(A:ℝ) < (b:ℝ)*2+2 := by
    exact_mod_cast (show Q+A < b*2+2 by dsimp [b]; omega)
  rw [e]
  change |2*(b:ℝ)/(Q:ℝ)-1-x| ≤ |(A:ℝ)/(Q:ℝ)-x|+2/(Q:ℝ)
  have H : 2*(b:ℝ)/(Q:ℝ)-1-x =
      (2*(b:ℝ)-(Q:ℝ)-(A:ℝ))/(Q:ℝ)+((A:ℝ)/(Q:ℝ)-x) := by
    field_simp [hQ'.ne']
    <;> ring
  rw [H]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hQ']
  have HH : |2*(b:ℝ)-(Q:ℝ)-(A:ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have F := div_le_div_of_nonneg_right HH hQ'.le
  linarith

end HermiteIntegerEvaluator

namespace HermiteArithmeticTrace
theorem widthThreshold_correct (q w k : ℕ) :
    widthThreshold q w ≤ k ↔ w ≤ (q+(k+1).log2)/2+2 := by
  let l := (k+1).log2
  have H (s : ℕ) : s ≤ l ↔ 2^s ≤ k+1 := by
    unfold l
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)
  have E : widthThreshold q w ≤ k ↔ (2^(2*(w-2)-q):ℕ) ≤ k+1 := by
    unfold widthThreshold
    omega
  rw [E,← H]
  change 2*(w-2)-q ≤ l ↔ w ≤ (q+l)/2+2
  omega

end HermiteArithmeticTrace



open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
open scoped Nat
set_option autoImplicit false

namespace HermiteIntegerEvaluator

def realHorner (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::as => a+x*realHorner x as

theorem realHorner_coefficients {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    realHorner x (List.ofFn a) = ∑ i : Fin n, a i*x^i.val := by
  induction n with
  | zero => simp [realHorner]
  | succ n ih =>
      rw [List.ofFn_succ,realHorner,ih,Fin.sum_univ_succ,Finset.mul_sum]
      simp only [Fin.val_zero,pow_zero,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.val_succ,pow_succ]
      ring

theorem decode_add (p : ℕ) (a b : ℤ) :
    decode p (a+b) = decode p a+decode p b := by
  simp [decode,Int.cast_add,add_div]

theorem decode_mul_error (p : ℕ) (a b : ℤ) :
    |decode p (multiply p a b)-decode p a*decode p b| ≤ (scale p:ℝ)⁻¹ := by
  rw [decode_multiply_round]
  obtain ⟨hl,hu⟩ := decoded_encode_error p (decode p a*decode p b)
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem decode_encode_abs_error (p : ℕ) (x : ℝ) :
    |decode p (encode p x)-x| ≤ (scale p:ℝ)⁻¹ := by
  obtain ⟨hl,hu⟩ := decoded_encode_error p x
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem abs_realHorner (x : ℝ) (hx : |x| ≤ 1) (as : List ℝ) :
    |realHorner x as| ≤ (as.map abs).sum := by
  induction as with
  | nil => simp [realHorner]
  | cons a as ih =>
      rw [realHorner,List.map_cons,List.sum_cons]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right hx (abs_nonneg (realHorner x as))
      rw [one_mul] at h
      exact add_le_add_right (h.trans ih) _

/-- Horner evaluation with rounded coefficients and rounded multiplications. -/
theorem horner_accuracy (p : ℕ) (w : ℤ) (x R : ℝ)
    (hw : |decode p w| ≤ 1) (hx : |x| ≤ 1) (as : List ℝ)
    (hcoeff : (as.map abs).sum ≤ R) :
    |decode p (horner p w (as.map (encode p)))-realHorner x as| ≤
      as.length*(2*(scale p:ℝ)⁻¹+R*|decode p w-x|) := by
  induction as with
  | nil => simp [realHorner,horner,decode]
  | cons a as ih =>
      let S := horner p w (as.map (encode p))
      let T := realHorner x as
      have hcoeff' : (as.map abs).sum ≤ R := by simp at hcoeff; linarith [abs_nonneg a]
      have hIH := ih hcoeff'
      have hT := (abs_realHorner x hx as).trans hcoeff'
      have hE := decode_encode_abs_error p a
      have hM := decode_mul_error p w S
      have eMul :
          |decode p w*decode p S-x*T| ≤ |decode p S-T|+R*|decode p w-x| := by
        have E : decode p w*decode p S-x*T =
            decode p w*(decode p S-T)+(decode p w-x)*T := by ring
        rw [E]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul]
        exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hw (abs_nonneg (decode p S-T)))
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hT (abs_nonneg (decode p w-x)))
      rw [List.map_cons,horner,decode_add,realHorner]
      change |decode p (encode p a)+decode p (multiply p w S)-(a+x*T)| ≤ _
      have E : decode p (encode p a)+decode p (multiply p w S)-(a+x*T) =
          (decode p (encode p a)-a)+((decode p (multiply p w S)-decode p w*decode p S)+
            (decode p w*decode p S-x*T)) := by ring
      rw [E]
      refine (abs_add_le _ _).trans
        (add_le_add hE ((abs_add_le _ _).trans (add_le_add hM eMul))) |>.trans ?_
      change |decode p S-T| ≤ as.length*(2*(scale p:ℝ)⁻¹+R*|decode p w-x|) at hIH
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith


private noncomputable def arcTerm (x : ℝ) (n : ℕ) : ℝ :=
  (-1)^n*x^(2*n+1)/((2*n+1:ℕ):ℝ)

theorem oscillator_arctan_tail (x : ℝ) (hx : |x| ≤ 9/10) (N : ℕ) :
    |Real.arctan x - ∑ n ∈ Finset.range N, arcTerm x n| ≤ 5*(81/100:ℝ)^N := by
  let r : ℝ := 81/100
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have HS : HasSum (arcTerm x) (Real.arctan x) := by
    have H := Real.hasSum_arctan (show ‖x‖ < 1 by rw [Real.norm_eq_abs]; linarith)
    exact H
  have hterm (n : ℕ) : ‖arcTerm x (n+N)‖ ≤ (9/10:ℝ)*r^N*r^n := by
    unfold arcTerm
    simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rw [abs_of_nonneg (show (0:ℝ) ≤ ((2*(n+N)+1:ℕ):ℝ) by positivity)]
    have hd : (1:ℝ) ≤ ((2*(n+N)+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*(n+N)+1 by omega)
    have H := pow_le_pow_left₀ (abs_nonneg x) hx (2*(n+N)+1)
    refine (div_le_self (by positivity) hd).trans (H.trans_eq ?_)
    rw [show 2*(n+N)+1 = 2*N+2*n+1 by omega,pow_succ,pow_add,pow_mul,pow_mul]
    norm_num [r]
    ring
  have geom : HasSum (fun n : ℕ => (9/10:ℝ)*r^N*r^n) ((9/10)*r^N*(1-r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left _
  have E := HS.summable.sum_add_tsum_nat_add N
  rw [HS.tsum_eq] at E
  have G : Summable (fun n : ℕ => arcTerm x (n+N)) := (summable_nat_add_iff N).mpr HS.summable
  have T : |Real.arctan x - ∑ n ∈ Finset.range N, arcTerm x n| ≤ ((9/10:ℝ)*r^N*(1-r)⁻¹) := by
    rw [← E,add_sub_cancel_left,← Real.norm_eq_abs]
    exact tsum_of_norm_bounded geom hterm
  refine T.trans ?_
  have h : (9/10:ℝ)*(1-r)⁻¹ ≤ 5 := by norm_num [r]
  nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hr₀ N)]


private noncomputable def arctanRational (j : ℕ) : ℝ := (-1)^j/(2*(j:ℝ)+1)

private theorem abs_arctanRational (j : ℕ) : |arctanRational j| ≤ 1 := by
  unfold arctanRational
  rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity)]
  exact div_le_self zero_le_one (by nlinarith [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ 2*(j:ℝ)+1)

theorem arctanWord_accuracy (q p N K : ℕ) (γ : ℝ) (t : ℤ)
    (ht : |decode p t| ≤ 9/10) :
    let T := decode p t
    let ε := (scale p:ℝ)⁻¹
    |decode p (arctanWord p (constants q p N K γ) t)-Real.arctan T| ≤
      ((N:ℝ)*((N:ℝ)+2)+1)*ε+5*(81/100:ℝ)^N := by
  intro T ε
  let a : Fin N → ℝ := fun j => arctanRational j.val
  let coeff := List.ofFn a
  let X := square p t
  let R := horner p X (coeff.map (encode p))
  let I := realHorner (T^2) coeff
  have eqC : (constants q p N K γ).arctanCoefficients = coeff.map (encode p) := by
    simp only [constants,coeff,List.map_ofFn,Function.comp_def,a,arctanRational]
  have hCoeff : (coeff.map abs).sum ≤ N := by
    have h : (List.ofFn (fun j : Fin N => |a j|)).sum ≤
        (List.ofFn (fun _ : Fin N => (1:ℝ))).sum := by
      rw [List.sum_ofFn,List.sum_ofFn]
      exact Finset.sum_le_sum (fun j _ => abs_arctanRational j.val)
    simpa [coeff,List.map_ofFn,List.sum_ofFn] using h
  have hT : |T| ≤ 1 := ht.trans (by norm_num)
  have hTx : T^2 ≤ 1 := by
    have H := pow_le_pow_left₀ (abs_nonneg T) hT 2
    simpa using H
  have hmul := decode_mul_error p t t
  have hErr : |decode p X-T^2| ≤ ε := by
    simpa [X,square,T,pow_two,ε] using hmul
  have hX0 : 0 ≤ decode p X := by
    have h : 0 ≤ multiply p t t := by unfold multiply; exact Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le
    unfold decode
    exact div_nonneg (by exact_mod_cast h) (by exact_mod_cast (scale_pos p).le)
  have hX1 : decode p X ≤ T^2 := by
    rw [show X = multiply p t t from rfl,decode_multiply_round]
    exact (decoded_encode_error p (decode p t*decode p t)).1.trans_eq (by simp [pow_two,T])
  have hX : |decode p X| ≤ 1 := by rw [abs_of_nonneg hX0]; exact hX1.trans hTx
  have hHI := horner_accuracy p X (T^2) N hX
    (by simpa only [abs_of_nonneg (sq_nonneg T)] using hTx) coeff hCoeff
  have hH : |decode p R-I| ≤ (N:ℝ)*(2*ε+(N:ℝ)*ε) := by
    have e : coeff.length = N := List.length_ofFn
    exact hHI.trans (by rw [e]; gcongr)
  have hTrunc : |T*I-Real.arctan T| ≤ 5*(81/100:ℝ)^N := by
    have Eq : T*I = ∑ n ∈ Finset.range N, arcTerm T n := by
      unfold I coeff
      rw [realHorner_coefficients,Finset.mul_sum,Fin.sum_univ_eq_sum_range
        (fun i => T*(arctanRational i*(T^2)^i))]
      apply Finset.sum_congr rfl
      intro i _
      unfold arctanRational arcTerm
      rw [← pow_mul,pow_succ]
      push_cast
      ring
    rw [Eq,abs_sub_comm]
    exact oscillator_arctan_tail T ht N
  unfold arctanWord
  rw [eqC]
  change |decode p (multiply p t R)-Real.arctan T| ≤ _
  have hR : |decode p (multiply p t R)-T*decode p R| ≤ ε := decode_mul_error p t R
  have hm : |T*decode p R-T*I| ≤ (N:ℝ)*(2*ε+(N:ℝ)*ε) := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul hT hH (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hE : decode p (multiply p t R)-Real.arctan T =
      (decode p (multiply p t R)-T*decode p R)+
      ((T*decode p R-T*I)+(T*I-Real.arctan T)) := by ring
  rw [hE]
  refine (abs_add_le _ _).trans (add_le_add hR ((abs_add_le _ _).trans (add_le_add hm hTrunc))) |>.trans_eq ?_
  ring

theorem oscillator_mul_stability (a b x y : ℝ) :
    |a*b-x*y| ≤ |a| * |b-y|+|y| * |a-x| := by
  calc
    _ = |a*(b-y)+(a-x)*y| := by congr 1; ring
    _ ≤ _ := by
      have h := abs_add_le (a*(b-y)) ((a-x)*y)
      rw [abs_mul,abs_mul,mul_comm |a-x|] at h
      exact h

theorem oscillator_sqrt_stability (a b m : ℝ) (hm : 0 < m)
    (ha : m^2 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a-Real.sqrt b| ≤ |a-b|/m := by
  have ha₀ : 0 ≤ a := (sq_nonneg m).trans ha
  have hma : m ≤ Real.sqrt a := (sq_le_sq₀ hm.le (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt ha₀])
  have H : (Real.sqrt a-Real.sqrt b)*(Real.sqrt a+Real.sqrt b) = a-b := by
    calc
      _ = (Real.sqrt a)^2-(Real.sqrt b)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ha₀,Real.sq_sqrt hb]
  have HE : |Real.sqrt a-Real.sqrt b| * (Real.sqrt a+Real.sqrt b) = |a-b| := by
    rw [← H,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  apply (le_div_iff₀ hm).mpr
  rw [← HE]
  exact mul_le_mul_of_nonneg_left (hma.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (abs_nonneg _)

theorem oscillator_div_stability (a b x y m : ℝ) (hm : 0 < m) (hb : m ≤ b) (hy : m ≤ y) :
    |a/b-x/y| ≤ |a-x|/m+|x| * |y-b|/m^2 := by
  have hbp := hm.trans_le hb
  have hyp := hm.trans_le hy
  have hem : 0 < m^2 := by positivity
  have hby : 0 < b*y := by positivity
  have e : a/b-x/y = (a-x)/b+x*(y-b)/(b*y) := by
    field_simp [hbp.ne',hyp.ne']
    <;> ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_of_pos hbp,abs_of_pos hby]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hm hb)
    (div_le_div_of_nonneg_left (by positivity) hem
      (by simpa only [pow_two] using mul_le_mul hb hy hm.le hbp.le))


theorem decode_mono (p : ℕ) {a b : ℤ} (h : a ≤ b) : decode p a ≤ decode p b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast (scale_pos p).le)

theorem decode_neg (p : ℕ) (a : ℤ) : decode p (-a) = -decode p a := by
  simp [decode,neg_div]

theorem decode_sub (p : ℕ) (a b : ℤ) : decode p (a-b) = decode p a-decode p b := by
  simp [decode,sub_div]

theorem decode_two_mul (p : ℕ) (a : ℤ) : decode p (2*a) = 2*decode p a := by
  simp [decode,mul_div_assoc]

theorem decode_clip (p : ℕ) (a b x : ℤ) :
    decode p (clip a b x) = max (decode p a) (min (decode p b) (decode p x)) := by
  rcases le_total b x with h|h
  · rw [clip,min_eq_left h,min_eq_left (decode_mono p h)]
    rcases le_total a b with h'|h'
    · rw [max_eq_right h',max_eq_right (decode_mono p h')]
    · rw [max_eq_left h',max_eq_left (decode_mono p h')]
  · rw [clip,min_eq_right h,min_eq_right (decode_mono p h)]
    rcases le_total a x with h'|h'
    · rw [max_eq_right h',max_eq_right (decode_mono p h')]
    · rw [max_eq_left h',max_eq_left (decode_mono p h')]

theorem abs_clip_error (a b x a' b' x' : ℝ) :
    |max a (min b x)-max a' (min b' x')| ≤ |a-a'|+|b-b'|+|x-x'| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  apply max_le
  · linarith [abs_nonneg (b-b'),abs_nonneg (x-x')]
  · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    apply max_le
    · linarith [abs_nonneg (a-a'),abs_nonneg (x-x')]
    · linarith [abs_nonneg (a-a'),abs_nonneg (b-b')]

theorem decode_ratio_error (p : ℕ) (a b : ℤ) (hb : 0 < b) :
    |decode p (ratio p a b)-decode p a/decode p b| ≤ (scale p:ℝ)⁻¹ := by
  rw [decode_ratio_round p a b hb]
  exact decode_encode_abs_error p _

theorem decoded_input_coordinate (p : ℕ) (a d : ℤ) (x r : ℝ)
    (hd : 1/2 ≤ decode p d) (hr : 1/2 ≤ r) :
    let U := clip (-encode p (9/10)) (encode p (9/10)) (ratio p a (2*d))
    let u := max (-(9/10)) (min (9/10) (x/(2*r)))
    |decode p U-u| ≤ 3*(scale p:ℝ)⁻¹+|decode p a-x|+2*|x| * |decode p d-r| := by
  intro U u
  let z := ratio p a (2*d)
  have he : |decode p (encode p (9/10))-9/10| ≤ (scale p:ℝ)⁻¹ :=
    decode_encode_abs_error p _
  have hn : |decode p (-encode p (9/10))-(-(9/10))| ≤ (scale p:ℝ)⁻¹ := by
    rw [decode_neg,neg_sub_neg,abs_sub_comm]
    exact he
  have hd' : 1 ≤ decode p (2*d) := by rw [decode_two_mul]; linarith
  have hpos : 0 < 2*d := by
    by_contra! h
    have H := decode_mono p h
    have H0 : decode p 0 = 0 := by simp [decode]
    rw [H0] at H
    linarith
  have hQ := decode_ratio_error p a (2*d) hpos
  have hD := oscillator_div_stability (decode p a) (decode p (2*d)) x (2*r) 1
    zero_lt_one hd' (by linarith)
  have E : |2*r-decode p (2*d)| = 2*|decode p d-r| := by
    rw [decode_two_mul,show 2*r-2*decode p d = 2*(r-decode p d) by ring,abs_mul,abs_of_pos (by norm_num)]
    rw [abs_sub_comm r (decode p d)]
  rw [E] at hD
  norm_num at hD
  have H : |decode p z-x/(2*r)| ≤ (scale p:ℝ)⁻¹+|decode p a-x|+2*|x| * |decode p d-r| := by
    have h : decode p z-x/(2*r) =
        (decode p z-decode p a/decode p (2*d))+(decode p a/decode p (2*d)-x/(2*r)) := by ring
    rw [h]
    exact (abs_add_le _ _).trans (by dsimp [z] at hQ ⊢; linarith [hQ,hD])
  change |decode p (clip (-encode p (9/10)) (encode p (9/10)) z)-u| ≤ _
  rw [decode_clip]
  exact (abs_clip_error _ _ _ _ _ _).trans (by linarith [hn,he,H])

theorem oscillator_reduce_phase (θ approx period : ℝ) (hp : 0 < period) :
    let j : ℤ := ⌊approx/period+1/2⌋
    let r := approx-(j:ℝ)*period
    |r| ≤ period/2 ∧
    |Real.cos θ-Real.cos r| ≤ |θ-approx|+|(j:ℝ)| * |period-2*Real.pi| ∧
    |Real.sin θ-Real.sin r| ≤ |θ-approx|+|(j:ℝ)| * |period-2*Real.pi| ∧
    |(j:ℝ)| ≤ |approx| / period+1 := by
  intro j r
  have hj₀ := Int.floor_le (approx/period+1/2)
  have hj₁ := Int.lt_floor_add_one (approx/period+1/2)
  change (j:ℝ) ≤ approx/period+1/2 at hj₀
  change approx/period+1/2 < (j:ℝ)+1 at hj₁
  have h₀ : (j:ℝ)-1/2 ≤ approx/period := by linarith
  have h₁ : approx/period ≤ (j:ℝ)+1/2 := by linarith
  have hr₀ := (le_div_iff₀ hp).mp h₀
  have hr₁ := (div_le_iff₀ hp).mp h₁
  have hdist : θ-(j:ℝ)*(2*Real.pi)-r =
      (θ-approx)+(j:ℝ)*(period-2*Real.pi) := by dsimp [r]; ring
  have hdist' := abs_add_le (θ-approx) ((j:ℝ)*(period-2*Real.pi))
  rw [← hdist,abs_mul] at hdist'
  refine ⟨?_,?_,?_,?_⟩
  · apply abs_le.mpr
    dsimp [r]
    constructor <;> linarith
  · rw [← Real.cos_sub_int_mul_two_pi θ j]
    exact (Real.abs_cos_sub_cos_le _ _).trans hdist'
  · rw [← Real.sin_sub_int_mul_two_pi θ j]
    exact (Real.abs_sin_sub_sin_le _ _).trans hdist'
  · have H : |(j:ℝ)-approx/period| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    calc
      _ = |approx/period+((j:ℝ)-approx/period)| := by congr 1; ring
      _ ≤ |approx/period|+|(j:ℝ)-approx/period| := abs_add_le _ _
      _ ≤ _ := by rw [abs_div,abs_of_pos hp]; linarith

private theorem abs_tail_from_geometric (a : ℕ → ℝ) (s R ρ : ℝ) (N : ℕ)
    (hS : HasSum a s) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hA : ∀ j, |a (j+N)| ≤ R*ρ^j) :
    |s-∑ j ∈ Finset.range N, a j| ≤ R*(1-ρ)⁻¹ := by
  have E := hS.summable.sum_add_tsum_nat_add N
  rw [hS.tsum_eq] at E
  have G := (hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left R
  rw [← E,add_sub_cancel_left,← Real.norm_eq_abs]
  exact tsum_of_norm_bounded G (fun j => by simpa [Real.norm_eq_abs] using hA j)

noncomputable def factorialCoeff (A : ℝ) (j : ℕ) : ℝ :=
  A^j/(Nat.factorial j:ℝ)

private theorem factorialCoeff_step (A : ℝ) (j : ℕ) :
    factorialCoeff A (j+1) = factorialCoeff A j*(A/(j+1:ℝ)) := by
  unfold factorialCoeff
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
  push_cast
  field_simp [show (Nat.factorial j:ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_pos j).ne']
  <;> ring

private theorem factorialCoeff_decay (A : ℝ) (_hA : 0 ≤ A) (L : ℕ)
    (hL : 2*A ≤ L) (j : ℕ) :
    factorialCoeff A (j+L) ≤ factorialCoeff A L*(1/2:ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show j+1+L = (j+L)+1 by omega,factorialCoeff_step,pow_succ,← mul_assoc]
      have h : A/((j+L:ℕ)+1:ℝ) ≤ 1/2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      exact mul_le_mul ih h (by positivity) (by unfold factorialCoeff; positivity)

private theorem factorial_term_bound (x A : ℝ) (hx : |x| ≤ A) (m : ℕ) :
    |x^m/(Nat.factorial m:ℝ)| ≤ factorialCoeff A m := by
  have h : (0:ℝ) ≤ (Nat.factorial m:ℝ) := by positivity
  rw [abs_div,abs_of_nonneg h,abs_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) h

theorem oscillator_exp_taylor (A x : ℝ) (hx : |x| ≤ A) (L N : ℕ) (hL : 2*A ≤ L) :
    |Real.exp x-∑ j ∈ Finset.range (L+N), x^j/(Nat.factorial j:ℝ)| ≤
      2*factorialCoeff A L*(1/2:ℝ)^N := by
  have hA := (abs_nonneg x).trans hx
  have HS : HasSum (fun j : ℕ => x^j/(Nat.factorial j:ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have H (j : ℕ) : |x^(j+(L+N))/(Nat.factorial (j+(L+N)):ℝ)| ≤
      (factorialCoeff A L*(1/2:ℝ)^N)*(1/2:ℝ)^j := by
    calc
      _ ≤ _ := factorial_term_bound x A hx _
      _ ≤ factorialCoeff A L*(1/2:ℝ)^(N+j) := by
        rw [show j+(L+N) = N+j+L by omega]
        exact factorialCoeff_decay A hA L hL (N+j)
      _ = _ := by rw [pow_add,mul_assoc]
  have h := abs_tail_from_geometric _ _ _ (1/2) (L+N) HS (by norm_num) (by norm_num) H
  convert h using 1 <;> norm_num <;> ring

noncomputable def trigTerm (x : ℝ) (p j : ℕ) : ℝ :=
  (-1)^j*x^(2*j+p)/(Nat.factorial (2*j+p):ℝ)

theorem oscillator_trig_taylor (A x : ℝ) (hx : |x| ≤ A) (p L N : ℕ) (hp : p ≤ 1)
    (hL : 2*A ≤ L) :
    |(if p=0 then Real.cos x else Real.sin x)-∑ j ∈ Finset.range (L+N), trigTerm x p j| ≤
      2*factorialCoeff A L*(1/2:ℝ)^N := by
  have hA := (abs_nonneg x).trans hx
  have HS : HasSum (trigTerm x p) (if p=0 then Real.cos x else Real.sin x) := by
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · have E : trigTerm x 0 = (fun j : ℕ => (-1)^j*x^(2*j)/(Nat.factorial (2*j):ℝ)) := by
        funext j
        rfl
      rw [E,if_pos rfl]
      exact Real.hasSum_cos x
    · change HasSum (fun j : ℕ => (-1)^j*x^(2*j+1)/(Nat.factorial (2*j+1):ℝ)) (Real.sin x)
      exact Real.hasSum_sin x
  have H (j : ℕ) : |trigTerm x p (j+(L+N))| ≤
      (factorialCoeff A L*(1/2:ℝ)^N)*(1/2:ℝ)^j := by
    have H' : |trigTerm x p (j+(L+N))| ≤ factorialCoeff A (2*(j+(L+N))+p) := by
      unfold trigTerm
      simp only [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      rw [abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial (2*(j+(L+N))+p):ℝ))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
    let k := 2*(j+(L+N))+p-L
    have e : 2*(j+(L+N))+p = k+L := by dsimp [k]; omega
    rw [e] at H'
    refine H'.trans ((factorialCoeff_decay A hA L hL k).trans ?_)
    rw [mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold factorialCoeff; positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [k]; omega)
  have h := abs_tail_from_geometric _ _ _ (1/2) (L+N) HS (by norm_num) (by norm_num) H
  convert h using 1 <;> norm_num <;> ring

theorem decode_phaseReduce (p : ℕ) (θ period : ℤ) (hp : 0 < period) :
    decode p (phaseReduce θ period) =
      decode p θ-(⌊decode p θ/decode p period+1/2⌋:ℝ)*decode p period := by
  let Q : ℝ := scale p
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast scale_pos p
  have hper : (0:ℝ) < period := by exact_mod_cast hp
  have H : (2*θ+period)/(2*period) = ⌊decode p θ/decode p period+1/2⌋ := by
    have H' : decode p θ/decode p period+1/2 =
        ((2*θ+period:ℤ):ℝ)/((2*period:ℤ):ℝ) := by
      unfold decode
      change ((θ:ℝ)/Q)/((period:ℝ)/Q)+1/2 = _
      push_cast
      field_simp [hQ.ne',hper.ne']
      <;> ring
    rw [H',Int.floor_div_cast_of_nonneg (by positivity),Int.floor_intCast]
  rw [phaseReduce,H,decode_sub]
  unfold decode
  push_cast
  ring

theorem phaseReduce_accuracy (p : ℕ) (θ period : ℤ) (hp : 0 < period) (ideal : ℝ) :
    let a := decode p θ
    let P := decode p period
    let r := decode p (phaseReduce θ period)
    |r| ≤ P/2 ∧
    |Real.cos ideal-Real.cos r| ≤ |ideal-a|+(|a|/P+1)*|P-2*Real.pi| ∧
    |Real.sin ideal-Real.sin r| ≤ |ideal-a|+(|a|/P+1)*|P-2*Real.pi| := by
  intro a P r
  have hp' : 0 < P := by
    unfold P decode
    exact div_pos (by exact_mod_cast hp) (by exact_mod_cast scale_pos p)
  have H := oscillator_reduce_phase ideal a P hp'
  change |a-(⌊a/P+1/2⌋:ℝ)*P| ≤ P/2 ∧ _ at H
  have eqR : r = a-(⌊a/P+1/2⌋:ℝ)*P := decode_phaseReduce p θ period hp
  rw [← eqR] at H
  exact ⟨H.1,H.2.1.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right H.2.2.2 (abs_nonneg _)) _),
    H.2.2.1.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right H.2.2.2 (abs_nonneg _)) _)⟩

theorem abs_factorialCoeff_exp (A : ℝ) (hA : 0 ≤ A) (j : ℕ) :
    factorialCoeff A j ≤ Real.exp A := by
  have H : HasSum (factorialCoeff A) (Real.exp A) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp A
  rw [← H.tsum_eq]
  exact H.summable.le_tsum j (fun k _ => by unfold factorialCoeff; positivity)

noncomputable def trigRational (d j : ℕ) : ℝ :=
  (-1)^j*factorialCoeff 4 (2*j+d)

theorem abs_trigRational (d j : ℕ) : |trigRational d j| ≤ Real.exp 4 := by
  unfold trigRational
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by unfold factorialCoeff; positivity)]
  exact abs_factorialCoeff_exp 4 (by norm_num) _

theorem normalized_trig_horner (d N : ℕ) (v : ℝ) :
    v^d*realHorner (v^2) (List.ofFn fun j : Fin N => trigRational d j.val) =
      ∑ j ∈ Finset.range N, trigTerm (4*v) d j := by
  rw [realHorner_coefficients,Finset.mul_sum]
  have E : (∑ i : Fin N, v^d*(trigRational d i.val*(v^2)^i.val)) =
       ∑ i ∈ Finset.range N, v^d*(trigRational d i*(v^2)^i) :=
    Fin.sum_univ_eq_sum_range (fun j => v^d*(trigRational d j*(v^2)^j)) N
  rw [E]
  apply Finset.sum_congr rfl
  intro j _
  unfold trigRational factorialCoeff trigTerm
  rw [mul_pow,pow_add,← pow_mul]
  ring


private noncomputable def smoothstep (v : ℝ) : ℝ := v^3*(10-15*v+6*v^2)

theorem ramp_clip_exact (v : ℝ) : ramp v = smoothstep (max 0 (min 1 v)) := by
  by_cases hv : v ≤ 0
  · rw [min_eq_right (hv.trans zero_le_one),max_eq_left hv]
    rcases hv.eq_or_lt with rfl|h
    · norm_num [ramp,posPow,smoothstep]
    · simp [ramp,posPow,smoothstep,not_le.mpr h,show ¬0 ≤ v-1 by linarith]
  · have h₀ : 0 ≤ v := le_of_not_ge hv
    by_cases h₁ : v ≤ 1
    · rw [min_eq_right h₁,max_eq_right h₀]
      rcases h₁.eq_or_lt with rfl|h
      · norm_num [ramp,posPow,smoothstep]
      · simp [ramp,posPow,smoothstep,h₀,show ¬0 ≤ v-1 by linarith]
        ring
    · rw [min_eq_left (le_of_not_ge h₁),max_eq_right zero_le_one]
      simp only [ramp,posPow,smoothstep,if_pos h₀,if_pos (show 0 ≤ v-1 by linarith)]
      ring

theorem decoded_scale (p : ℕ) : decode p (scale p) = 1 := by
  unfold decode
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  exact div_self hp.ne'

theorem decode_nat_mul (p : ℕ) (n : ℕ) (a : ℤ) :
    decode p ((n:ℤ)*a) = (n:ℝ)*decode p a := by
  unfold decode
  push_cast
  ring

theorem decode_upperRamp_error (p : ℕ) (u : ℤ) :
    let V := max 0 (min 1 (decode p u))
    |decode p (upperRamp p u)-smoothstep V| ≤ 69*(scale p:ℝ)⁻¹ := by
  intro V
  let v := clip 0 (scale p) u
  let v₂ := square p v
  let v₃ := multiply p v v₂
  let P := 10*scale p-15*v+6*v₂
  let ε := (scale p:ℝ)⁻¹
  have hV : decode p v = V := by
    dsimp [v,V]
    rw [decode_clip,decoded_scale]
    simp [decode]
  have hV₀ : 0 ≤ V := le_max_left _ _
  have hV₁ : V ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have he₂ := decode_mul_error p v v
  change |decode p v₂-decode p v*decode p v| ≤ ε at he₂
  rw [hV,← pow_two] at he₂
  have hv₂ : 0 ≤ decode p v₂ ∧ decode p v₂ ≤ 1 := by
    constructor
    · have h : 0 ≤ v₂ := by unfold v₂ square multiply; exact Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le
      simpa [decode] using (decode_mono p h)
    · dsimp [v₂,square]
      rw [decode_multiply_round]
      refine (decoded_encode_error p _).1.trans ?_
      rw [hV,← pow_two]
      simpa using pow_le_pow_left₀ hV₀ hV₁ 2
  have he₃ := decode_mul_error p v v₂
  change |decode p v₃-decode p v*decode p v₂| ≤ ε at he₃
  rw [hV] at he₃
  have H₃ : |decode p v₃-V^3| ≤ 2*ε := by
    rw [show decode p v₃-V^3 = (decode p v₃-V*decode p v₂)+V*(decode p v₂-V^2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hV₀]
    have h := mul_le_mul hV₁ he₂ (abs_nonneg _) zero_le_one
    linarith
  have hDecode : decode p P = 10-15*V+6*decode p v₂ := by
    change decode p ((10:ℕ)*scale p-(15:ℕ)*v+(6:ℕ)*v₂) = _
    rw [decode_add,decode_sub,decode_nat_mul,decode_nat_mul,decode_nat_mul,decoded_scale,hV]
    norm_num
  have HP : |decode p P-(10-15*V+6*V^2)| ≤ 6*ε := by
    rw [hDecode,show 10-15*V+6*decode p v₂-(10-15*V+6*V^2) = 6*(decode p v₂-V^2) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    exact mul_le_mul_of_nonneg_left he₂ (by norm_num)
  have HPoly : |10-15*V+6*V^2| ≤ 31 := by
    apply abs_le.mpr
    have H₀ : 0 ≤ V^2 := sq_nonneg V
    have H₁ : V^2 ≤ 1 := by simpa using pow_le_pow_left₀ hV₀ hV₁ 2
    constructor <;> linarith
  have Hcube : |decode p v₃| ≤ 1 := by
    have h : 0 ≤ decode p v₃ := by
      have hv : 0 ≤ v := le_max_left _ _
      have h₂ : 0 ≤ v₂ := Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le
      have hy : 0 ≤ v₃ := Int.ediv_nonneg (mul_nonneg hv h₂) (scale_pos p).le
      simpa [decode] using (decode_mono p hy)
    rw [abs_of_nonneg h]
    dsimp [v₃]
    rw [decode_multiply_round]
    exact (decoded_encode_error p _).1.trans (by
      rw [hV]; nlinarith [mul_le_mul hV₁ hv₂.2 hv₂.1 zero_le_one])
  have HR : |decode p v₃*decode p P-V^3*(10-15*V+6*V^2)| ≤ 68*ε := by
    refine (oscillator_mul_stability _ _ _ _).trans ?_
    have he : 0 ≤ ε := inv_nonneg.mpr (by exact_mod_cast (scale_pos p).le)
    have h1 := mul_le_mul Hcube HP (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul HPoly H₃ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 31)
    norm_num at h1
    linarith
  have hm := decode_mul_error p v₃ P
  change |decode p (multiply p v₃ P)-V^3*(10-15*V+6*V^2)| ≤ _
  rw [show decode p (multiply p v₃ P)-V^3*(10-15*V+6*V^2) =
      (decode p (multiply p v₃ P)-decode p v₃*decode p P)+
        (decode p v₃*decode p P-V^3*(10-15*V+6*V^2)) by ring]
  exact (abs_add_le _ _).trans (by dsimp [ε] at HR; linarith [hm,HR])

private theorem smoothstep_lipschitz (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |smoothstep x-smoothstep y| ≤ 120*|x-y| := by
  have H (n : ℕ) : |x^n-y^n| ≤ n*|x-y| := by
    refine (abs_pow_sub_pow_le x y n).trans ?_
    have hl : 0 ≤ max |x| |y| := le_max_of_le_left (abs_nonneg x)
    have hu : max |x| |y| ≤ 1 := max_le hx hy
    have H' : (max |x| |y|)^(n-1) ≤ 1 := pow_le_one₀ hl hu
    have h := mul_le_mul_of_nonneg_left H' (show 0 ≤ |x-y| * n by positivity)
    simpa [mul_comm] using h
  have E : smoothstep x-smoothstep y =
      (10*(x^3-y^3)-15*(x^4-y^4))+6*(x^5-y^5) := by unfold smoothstep; ring
  rw [E]
  refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl) |>.trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10),
    abs_of_pos (by norm_num : (0:ℝ) < 15),abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have h₃ := H 3
  have h₄ := H 4
  have h₅ := H 5
  norm_num at h₃ h₄ h₅
  linarith

theorem decoded_window_accuracy (p : ℕ) (u : ℤ) (x : ℝ)
    (hu : |decode p u| ≤ 1) (hx : |x| ≤ 1) :
    |decode p (window p u)-(1-ramp ((100*x^2-64)/17))| ≤
      909*(scale p:ℝ)⁻¹ + 1440*|decode p u-x| := by
  let ε := (scale p:ℝ)⁻¹
  let e := |decode p u-x|
  let V : ℤ := (100*square p u-64*scale p)/17
  let w : ℝ := (100*x^2-64)/17
  let clipR (x : ℝ) := max 0 (min 1 x)
  have he : 0 ≤ ε := inv_nonneg.mpr (by exact_mod_cast (scale_pos p).le)
  have hPow : |(decode p u)^2-x^2| ≤ 2*e := by
    refine (abs_pow_sub_pow_le _ _ 2).trans ?_
    have H : max |decode p u| |x| ≤ 1 := max_le hu hx
    dsimp [e]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left H (abs_nonneg (decode p u-x))]
  have hSq : |decode p (square p u)-x^2| ≤ ε+2*e := by
    have H := decode_mul_error p u u
    rw [← pow_two] at H
    change |decode p (square p u)-(decode p u)^2| ≤ ε at H
    have E : decode p (square p u)-x^2 =
        (decode p (square p u)-(decode p u)^2)+((decode p u)^2-x^2) := by ring
    rw [E]
    exact (abs_add_le _ _).trans (add_le_add H hPow)
  have hR : |decode p V-(100*decode p (square p u)-64)/17| ≤ ε := by
    have E : decode p (100*square p u-64*scale p) = 100*decode p (square p u)-64 := by
      change decode p ((100:ℕ)*square p u-(64:ℕ)*scale p) = _
      rw [decode_sub,decode_nat_mul,decode_nat_mul,decoded_scale]
      norm_num
    change |decode p ((100*square p u-64*scale p)/17)-_| ≤ _
    rw [decode_div_const_round _ _ _ (by norm_num),E]
    exact decode_encode_abs_error p _
  have hArg : |decode p V-w| ≤ 7*ε+12*e := by
    have E : decode p V-w = (decode p V-(100*decode p (square p u)-64)/17)+
        (100/17)*(decode p (square p u)-x^2) := by dsimp [w]; ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100/17)]
    have H := mul_le_mul_of_nonneg_left hSq (show 0 ≤ (100/17:ℝ) by norm_num)
    linarith [hR,H,abs_nonneg (decode p u-x)]
  have hClip : |clipR (decode p V)-clipR w| ≤ 7*ε+12*e := by
    have H := abs_clip_error 0 1 (decode p V) 0 1 w
    simp only [sub_self,abs_zero,add_zero,zero_add] at H
    exact H.trans hArg
  have hB (x : ℝ) : |clipR x| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨(by norm_num : -(1:ℝ) ≤ 0).trans (le_max_left _ _),
      max_le zero_le_one (min_le_left _ _)⟩
  have he' := decode_upperRamp_error p V
  change |decode p (upperRamp p V)-smoothstep (clipR (decode p V))| ≤ 69*ε at he'
  have H := (smoothstep_lipschitz _ _ (hB _) (hB _)).trans
    (mul_le_mul_of_nonneg_left hClip (show 0 ≤ (120:ℝ) by norm_num))
  change |decode p (scale p-upperRamp p V)-(1-ramp w)| ≤ _
  rw [decode_sub,decoded_scale,ramp_clip_exact w]
  change |1-decode p (upperRamp p V)-(1-smoothstep (clipR w))| ≤ _
  rw [show 1-decode p (upperRamp p V)-(1-smoothstep (clipR w)) =
      -(decode p (upperRamp p V)-smoothstep (clipR w)) by ring,abs_neg]
  rw [show decode p (upperRamp p V)-smoothstep (clipR w) =
      (decode p (upperRamp p V)-smoothstep (clipR (decode p V)))+
        (smoothstep (clipR (decode p V))-smoothstep (clipR w)) by ring]
  exact (abs_add_le _ _).trans (by dsimp [ε,e] at *; linarith)


open Set
theorem oscillator_arcsin_half_angle (x : ℝ) (hx : |x| ≤ 9/10) :
    let a := Real.sqrt (1-x^2)
    let t := x/(1+a)
    |t| ≤ 9/10 ∧ Real.arcsin x = 2*Real.arctan t := by
  intro a t
  have hx₂ : x^2 < 1 := by
    have H := mul_self_le_mul_self (abs_nonneg x) hx
    rw [← pow_two,sq_abs] at H
    nlinarith
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha₂ : a^2 = 1-x^2 := Real.sq_sqrt (by linarith)
  have ht : |t| ≤ 9/10 := by
    unfold t
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+a)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hx
  refine ⟨ht,?_⟩
  have hxx : x ∈ Ioo (-(1:ℝ)) 1 := by
    have H := abs_le.mp hx
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have htt := abs_le.mp ht
  rw [Real.two_mul_arctan (by linarith [htt.1]) (by linarith [htt.2]), Real.arcsin_eq_arctan hxx]
  congr 1
  unfold t
  have hd : 1+a ≠ 0 := by positivity
  have he : 1-(x/(1+a))^2 ≠ 0 := by
    intro H
    have H' := ha₂
    field_simp [hd] at H
    nlinarith
  have E : (1+a)^2-x^2 = 2*a*(1+a) := by nlinarith
  change x/a = _
  rw [show 1-(x/(1+a))^2 = ((1+a)^2-x^2)/(1+a)^2 by
    field_simp [hd] <;> ring,E]
  field_simp [ha.ne',hd] <;> ring

private theorem arctan_lipschitz (a b : ℝ) : |Real.arctan a-Real.arctan b| ≤ |a-b| := by
  have H (x : ℝ) : ‖deriv Real.arctan x‖ ≤ 1 := by
    rw [Real.deriv_arctan,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (by nlinarith [sq_nonneg x])
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt) (fun x _ => H x)
    (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem decoded_bulk_sqrt_error (p : ℕ) (u : ℤ) (hu : |decode p u| ≤ 9/10) :
    let g := squareRoot p (scale p-square p u)
    let g' := Real.sqrt (1-(decode p u)^2)
    |decode p g-g'| ≤ 4*(scale p:ℝ)⁻¹ ∧ 2/5 ≤ g' := by
  intro g g'
  let a := 1-(decode p u)^2
  let A := scale p-square p u
  let ε := (scale p:ℝ)⁻¹
  have hu₂ : (decode p u)^2 ≤ (9/10:ℝ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hA : (2/5:ℝ)^2 ≤ a := by unfold a; nlinarith
  have hA0 : 0 ≤ a := (sq_nonneg _).trans hA
  have hLo : (2/5:ℝ) ≤ g' := by
    change (2/5:ℝ) ≤ Real.sqrt a
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hA0]
  have eA : decode p A=1-decode p (square p u) := by
    change decode p (scale p-square p u) = _
    rw [decode_sub,decoded_scale]
  have hA' : |a-decode p A| ≤ ε := by
    rw [eA,show a-(1-decode p (square p u)) = decode p (square p u)-(decode p u)^2 by
      unfold a; ring]
    simpa only [square,pow_two,ε] using decode_mul_error p u u
  have hAd : 0 ≤ decode p A := by
    rw [eA]
    have H := (decoded_encode_error p (decode p u*decode p u)).1
    rw [← decode_multiply_round,← pow_two] at H
    change decode p (square p u) ≤ _ at H
    linarith
  have hAi : 0 ≤ A := by
    have H : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
    have E := (le_div_iff₀ H).mp hAd
    simp only [zero_mul] at E
    exact_mod_cast E
  have hr := decode_sqrt_error p A hAi
  have hr' : |decode p g-Real.sqrt (decode p A)| ≤ ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr hr.1)]
    linarith [hr.2]
  have hs := oscillator_sqrt_stability a (decode p A) (2/5) (by norm_num) hA hAd
  change |g'-Real.sqrt (decode p A)| ≤ _ at hs
  rw [abs_sub_comm g'] at hs
  have hd : |Real.sqrt (decode p A)-g'| ≤ (5/2)*ε := by
    have H := div_le_div_of_nonneg_right hA' (by norm_num : (0:ℝ) ≤ 2/5)
    linarith
  refine ⟨?_,hLo⟩
  rw [show decode p g-g' =
    (decode p g-Real.sqrt (decode p A))+(Real.sqrt (decode p A)-g') by ring]
  exact (abs_add_le _ _).trans (by dsimp [ε] at *; linarith [hr',hd])

theorem decoded_half_angle_accuracy (p : ℕ) (u : ℤ) (hu : |decode p u| ≤ 9/10)
    (hε : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let g := squareRoot p (scale p-square p u)
    let g' := Real.sqrt (1-(decode p u)^2)
    let t := ratio p u (scale p+g)
    |decode p t| ≤ 9/10 ∧ |decode p t-decode p u/(1+g')| ≤ 5*(scale p:ℝ)⁻¹ := by
  intro g g' t
  let ε := (scale p:ℝ)⁻¹
  obtain ⟨hE,hg'⟩ := decoded_bulk_sqrt_error p u hu
  change |decode p g-g'| ≤ 4*ε at hE
  have hg : (1/3:ℝ) ≤ decode p g := by
    have H := (abs_le.mp hE).1
    dsimp [ε] at hE H
    linarith
  have hh : decode p (scale p+g) = 1+decode p g := by rw [decode_add,decoded_scale]
  have hi : 0 < scale p+g := by
    have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
    have H : 0 < decode p (scale p+g) := by rw [hh]; linarith
    have H' := (div_pos_iff_of_pos_right hp).mp H
    exact_mod_cast H'
  have ht := decode_ratio_error p u (scale p+g) hi
  change |decode p t-decode p u/decode p (scale p+g)| ≤ ε at ht
  rw [hh] at ht
  have hd := oscillator_div_stability (decode p u) (1+decode p g) (decode p u) (1+g')
      1 zero_lt_one (by linarith) (by linarith)
  have he' : |decode p u/(1+decode p g)-decode p u/(1+g')| ≤ 4*ε := by
    simp only [sub_self,abs_zero,zero_div,zero_add,one_pow,div_one,add_sub_add_left_eq_sub] at hd
    rw [abs_sub_comm g'] at hd
    exact hd.trans (by
      have Q := mul_le_mul (hu.trans (by norm_num : (9/10:ℝ) ≤ 1)) hE (abs_nonneg _) zero_le_one
      linarith)
  have hT : |decode p t-decode p u/(1+g')| ≤ 5*ε := by
    rw [show decode p t-decode p u/(1+g') =
      (decode p t-decode p u/(1+decode p g))+
      (decode p u/(1+decode p g)-decode p u/(1+g')) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨?_,hT⟩
  have Habs : |decode p u/(1+g')| ≤ 9/14 := by
    rw [abs_div,abs_of_pos (by linarith : 0 < 1+g')]
    apply (div_le_iff₀ (by linarith : 0 < 1+g')).mpr
    linarith
  have e : decode p t = (decode p t-decode p u/(1+g'))+decode p u/(1+g') := by ring
  nth_rw 1 [e]
  exact (abs_add_le _ _).trans (by dsimp [ε] at hT; linarith [hT,Habs])

theorem decoded_bulk_angle_error (q p N K : ℕ) (γ : ℝ) (lam u : ℤ)
    (hu : |decode p u| ≤ 9/10) (hlam : 0 ≤ decode p lam)
    (hε : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let U := decode p u
    let lamR := decode p lam
    let ε := (scale p:ℝ)⁻¹
    let g := squareRoot p (scale p-square p u)
    let t := ratio p u (scale p+g)
    let θ := multiply p lam (multiply p u g+2*arctanWord p (constants q p N K γ) t)
    |decode p θ-lamR*(U*Real.sqrt (1-U^2)+Real.arcsin U)| ≤
      ε+lamR*((15+2*((N:ℝ)*((N:ℝ)+2)+1))*ε+10*(81/100:ℝ)^N) := by
  intro U lamR ε g t θ
  let G := Real.sqrt (1-U^2)
  let T := U/(1+G)
  let C := constants q p N K γ
  let A := arctanWord p C t
  obtain ⟨hg,_⟩ := decoded_bulk_sqrt_error p u hu
  obtain ⟨ht,ht'⟩ := decoded_half_angle_accuracy p u hu hε
  change |decode p g-G| ≤ 4*ε at hg
  change |decode p t-T| ≤ 5*ε at ht'
  have hg1 : |U| ≤ 1 := hu.trans (by norm_num)
  have hA := arctanWord_accuracy q p N K γ t ht
  change |decode p A-Real.arctan (decode p t)| ≤
    ((N:ℝ)*((N:ℝ)+2)+1)*ε+5*(81/100:ℝ)^N at hA
  have E := (oscillator_arcsin_half_angle U hu).2
  change Real.arcsin U = 2*Real.arctan T at E
  have hT := (arctan_lipschitz (decode p t) T).trans ht'
  have hArc : |2*decode p A-Real.arcsin U| ≤
      (10+2*((N:ℝ)*((N:ℝ)+2)+1))*ε+10*(81/100:ℝ)^N := by
    rw [E,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have H : decode p A-Real.arctan T =
      (decode p A-Real.arctan (decode p t))+(Real.arctan (decode p t)-Real.arctan T) := by ring
    rw [H]
    have HH := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hT))
      (show 0 ≤ (2:ℝ) by norm_num)
    linarith
  have hProd : |decode p (multiply p u g)-U*G| ≤ 5*ε := by
    have H := decode_mul_error p u g
    change |decode p (multiply p u g)-U*decode p g| ≤ ε at H
    rw [show decode p (multiply p u g)-U*G =
      (decode p (multiply p u g)-U*decode p g)+U*(decode p g-G) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hh := mul_le_mul hg1 hg (abs_nonneg _) zero_le_one
    linarith
  let word := multiply p u g+2*A
  have hW : |decode p word-(U*G+Real.arcsin U)| ≤
      (15+2*((N:ℝ)*((N:ℝ)+2)+1))*ε+10*(81/100:ℝ)^N := by
    dsimp only [word]
    rw [decode_add,decode_two_mul,show decode p (multiply p u g)+2*decode p A-
      (U*G+Real.arcsin U)=(decode p (multiply p u g)-U*G)+(2*decode p A-Real.arcsin U) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hM : |decode p θ-lamR*decode p word| ≤ ε := decode_mul_error p lam word
  change |decode p θ-lamR*(U*G+Real.arcsin U)| ≤ _
  rw [show decode p θ-lamR*(U*G+Real.arcsin U) =
      (decode p θ-lamR*decode p word)+lamR*(decode p word-(U*G+Real.arcsin U)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hlam]
  exact add_le_add hM (mul_le_mul_of_nonneg_left hW hlam)

end HermiteIntegerEvaluator


open Section5Verified.HermiteProposal Aux_w_53_hermite
open scoped BigOperators
set_option autoImplicit false

namespace HermiteIntegerEvaluator

noncomputable def lowNormalization (k : ℕ) : ℝ :=
  (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹*(Real.sqrt (k.factorial:ℝ))⁻¹

noncomputable def realLowCoefficient (k j : ℕ) : ℝ :=
  lowNormalization k * ((Polynomial.hermite k).coeff j : ℤ) *
    (2*Real.sqrt (bulkLambda k))^j

theorem realLowCoefficient_length (q p N K k : ℕ) (γ : ℝ) :
    ((constants q p N K γ).lowCoefficients k).length = k+1 := by
  simp [constants, Polynomial.natDegree_hermite]

theorem realLowCoefficient_encoded (q p N K k j : ℕ) (γ : ℝ) (hj : j < k+1) :
    ((constants q p N K γ).lowCoefficients k).getD j 0 =
      encode p (realLowCoefficient k j) := by
  have H (f : Fin (k+1) → ℤ) : (List.ofFn f).getD j 0 = f ⟨j,hj⟩ := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hj]
    rfl
  simp only [constants, Polynomial.natDegree_hermite]
  rw [H]
  rfl

theorem realLowCoefficient_outside (q p N K k j : ℕ) (γ : ℝ) (hj : k+1 ≤ j) :
    ((constants q p N K γ).lowCoefficients k).getD j 0 = 0 := by
  have H : ((constants q p N K γ).lowCoefficients k).length ≤ j := by
    rwa [realLowCoefficient_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none H]
  rfl

theorem low_hermite_wave_formula (k : ℕ) (u : ℝ) :
    section5_hermite_wave k (2*Real.sqrt (bulkLambda k)*u) =
      (∑ j ∈ Finset.range (k+1), realLowCoefficient k j * u^j) *
        Real.exp (-(bulkLambda k*u^2)) := by
  let d := Real.sqrt (bulkLambda k)
  let x := 2*d*u
  have hp : 0 ≤ bulkLambda k := by unfold bulkLambda; positivity
  have he : -(x^2/2) = 2*(-(bulkLambda k*u^2)) := by
    dsimp [x]
    rw [mul_pow,mul_pow,show d^2 = bulkLambda k from Real.sq_sqrt hp]
    ring
  have hExp : Real.sqrt (Real.exp (-(x^2/2))) = Real.exp (-(bulkLambda k*u^2)) := by
    rw [he, two_mul, Real.exp_add, ← pow_two, Real.sqrt_sq (Real.exp_pos _).le]
  have hGaussian : Real.sqrt (phi x) =
      (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹ * Real.exp (-(bulkLambda k*u^2)) := by
    rw [phi_def,Real.sqrt_mul (by positivity),Real.sqrt_inv,hExp]
  have hPoly : Hpoly k x = ∑ j ∈ Finset.range (k+1),
      ((Polynomial.hermite k).coeff j:ℤ)*(2*d)^j*u^j := by
    unfold Hpoly
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Polynomial.natDegree_hermite]
    apply Finset.sum_congr rfl
    intro j hj
    change ((Polynomial.hermite k).coeff j:ℝ)*x^j = _
    rw [show x^j = (2*d)^j*u^j from mul_pow _ _ _]
    ring
  change section5_hermite_wave k x = _
  rw [section5_hermite_wave,hGaussian,h1D,hPoly]
  have H : (∑ j ∈ Finset.range (k+1), realLowCoefficient k j * u^j) =
      lowNormalization k * (∑ j ∈ Finset.range (k+1),
        ((Polynomial.hermite k).coeff j:ℤ)*(2*d)^j*u^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold realLowCoefficient d
    ring
  rw [H]
  unfold lowNormalization
  ring

end HermiteIntegerEvaluator

open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace HermiteIntegerEvaluator
private def trigCore (p d n : ℕ) (v : ℤ) (cs : List ℤ) : ℤ :=
  if d=0 then horner p (square p v) cs
  else multiply p v (horner p (square p v) cs)

theorem trigCore_accuracy (p d L N : ℕ) (hd : d ≤ 1) (hL : 8 ≤ L)
    (r : ℝ) (v : ℤ) (hr : |r| ≤ 4)
    (hv : |decode p v| ≤ 1) (hV : |decode p v-r/4| ≤ (scale p:ℝ)⁻¹) :
    let n := L+N
    let B := (n:ℝ)*Real.exp 4
    let cs := (List.ofFn (fun j : Fin n => trigRational d j.val)).map (encode p)
    |decode p (trigCore p d n v cs)-(if d=0 then Real.cos r else Real.sin r)| ≤
      ((n:ℝ)*(2+3*B)+B+1)*(scale p:ℝ)⁻¹+2*factorialCoeff 4 L*(1/2:ℝ)^N := by
  intro n B cs
  let ε := (scale p:ℝ)⁻¹
  let u := r/4
  let t := square p v
  let as := List.ofFn (fun j : Fin n => trigRational d j.val)
  let Y := horner p t cs
  let E := realHorner (u^2) as
  have hε : 0 ≤ ε := inv_nonneg.mpr (by exact_mod_cast (scale_pos p).le)
  have hu : |u| ≤ 1 := by unfold u; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  have hu₂ : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hCoeff : (as.map abs).sum ≤ B := by
    unfold B as
    rw [List.map_ofFn,List.sum_ofFn]
    exact (Finset.sum_le_sum (fun (j : Fin n) _ => abs_trigRational d j.val)).trans_eq (by simp)
  have hU : (decode p v)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have ht0 : 0 ≤ decode p t := by
    have H : 0 ≤ t := Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le
    simpa [decode] using (decode_mono p H)
  have ht1 : decode p t ≤ 1 := by
    dsimp [t,square]
    rw [decode_multiply_round]
    exact (decoded_encode_error p _).1.trans (by simpa only [pow_two] using hU)
  have ht : |decode p t| ≤ 1 := by rwa [abs_of_nonneg ht0]
  have hT : |decode p t-u^2| ≤ 3*ε := by
    have he := decode_mul_error p v v
    change |decode p t-decode p v*decode p v| ≤ ε at he
    have hxy : |(decode p v)^2-u^2| ≤ 2*ε := by
      have H : max |decode p v| |u| ≤ 1 := max_le hv hu
      have hh := abs_pow_sub_pow_le (decode p v) u 2
      norm_num at hh
      have h := mul_le_mul hV H (le_max_of_le_left (abs_nonneg _)) hε
      linarith [hh,h]
    have eq : decode p t-u^2 =
        (decode p t-decode p v*decode p v)+((decode p v)^2-u^2) := by ring
    rw [eq]
    exact (abs_add_le _ _).trans (by linarith [he,hxy])
  have hH := horner_accuracy p t (u^2) B ht (by rwa [abs_of_nonneg (sq_nonneg u)]) as hCoeff
  have HH : |decode p Y-E| ≤ (n:ℝ)*(2+3*B)*ε := by
    have Hn : as.length = n := List.length_ofFn
    have h : (0:ℝ) ≤ B := by dsimp [B]; positivity
    refine hH.trans ?_
    rw [Hn]
    calc
      _ ≤ n*(2*ε+B*(3*ε)) := by gcongr
      _ = _ := by ring
  have Hreal : u^d*E = ∑ j ∈ Finset.range n, trigTerm r d j := by
    have eu : 4*u=r := by dsimp [u]; ring
    simpa only [eu] using normalized_trig_horner d n u
  have hReal := oscillator_trig_taylor 4 r hr d L N hd (by exact_mod_cast hL)
  have hApprox : |decode p (trigCore p d n v cs)-u^d*E| ≤
      ((n:ℝ)*(2+3*B)+B+1)*ε := by
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · simp only [trigCore,if_true,pow_zero,one_mul]
      change |decode p Y-E| ≤ _
      exact HH.trans (by
        have h : (0:ℝ) ≤ B := by dsimp [B]; positivity
        nlinarith [mul_nonneg h hε])
    · simp only [trigCore,one_ne_zero,if_false,pow_one]
      change |decode p (multiply p v Y)-u*E| ≤ _
      have hE : |E| ≤ B := (abs_realHorner (u^2) (by rwa [abs_of_nonneg (sq_nonneg u)]) _).trans hCoeff
      have hCross := oscillator_mul_stability (decode p v) (decode p Y) u E
      have h0 := mul_le_mul hv HH (abs_nonneg _) zero_le_one
      have h1 := mul_le_mul hE hV (abs_nonneg _) (hE.trans' (abs_nonneg E))
      have hM := decode_mul_error p v Y
      rw [show decode p (multiply p v Y)-u*E =
          (decode p (multiply p v Y)-decode p v*decode p Y)+
          (decode p v*decode p Y-u*E) by ring]
      refine (abs_add_le _ _).trans ?_
      dsimp [ε] at *
      nlinarith [h0,h1,hCross,hM]
  rw [← Hreal] at hReal
  rw [show decode p (trigCore p d n v cs)-(if d=0 then Real.cos r else Real.sin r) =
    (decode p (trigCore p d n v cs)-u^d*E)+(u^d*E-(if d=0 then Real.cos r else Real.sin r)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hApprox (by rwa [abs_sub_comm]))


theorem signedTrig_accuracy (q p L N K : ℕ) (γ : ℝ) (k : ℕ) (θ : ℤ)
    (hL : 8 ≤ L) (hp : (scale p:ℝ)⁻¹ ≤ 1/100) (ideal : ℝ) :
    let n := L+N
    let B := (n:ℝ)*Real.exp 4
    let C := constants q p n K γ
    |decode p (signedTrig p C k θ)-
      (-1:ℝ)^(k/2)*(if k%2=0 then Real.cos ideal else Real.sin ideal)| ≤
      ((n:ℝ)*(2+3*B)+B+|decode p θ|+2)*(scale p:ℝ)⁻¹+
      2*factorialCoeff 4 L*(1/2:ℝ)^N+|ideal-decode p θ| := by
  intro n B C
  let ε := (scale p:ℝ)⁻¹
  let w := phaseReduce θ C.period
  let r := decode p w
  let v := w/4
  let d := k%2
  let P := decode p C.period
  have hEnc := decoded_encode_error p (2*Real.pi)
  change P ≤ 2*Real.pi ∧ 2*Real.pi-P < ε at hEnc
  have hP₀ : 1 ≤ P := by dsimp [ε] at hEnc; linarith [Real.pi_gt_three]
  have hP₁ : P ≤ 7 := by linarith [Real.pi_lt_d2,hEnc.1]
  have hP : 0 < C.period := by
    have H : (0:ℝ) < P := by linarith
    have S : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
    have HH : (0:ℝ) < C.period := (div_pos_iff_of_pos_right S).mp H
    exact_mod_cast HH
  have hPhase := phaseReduce_accuracy p θ C.period hP ideal
  change |r| ≤ P/2 ∧ _ at hPhase
  have hr : |r| ≤ 4 := by linarith [hPhase.1]
  have hv : |decode p v-r/4| ≤ ε := by
    change |decode p (w/4)-decode p w/4| ≤ _
    rw [decode_div_const_round _ _ _ (by norm_num)]
    exact decode_encode_abs_error p _
  have hv' : |decode p v| ≤ 1 := by
    have E : decode p v = (decode p v-r/4)+r/4 := by ring
    nth_rw 1 [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    dsimp [ε] at hv
    linarith [hPhase.1]
  let cs := (List.ofFn (fun j : Fin n => trigRational d j.val)).map (encode p)
  have hc : cs = if d=0 then C.cosCoefficients else C.sinCoefficients := by
    rcases (show d=0 ∨ d=1 by dsimp [d]; omega) with hh|hh
    · simp only [cs,hh,if_true,C,constants,List.map_ofFn,Function.comp_def,trigRational,factorialCoeff,add_zero]
      congr 1
      funext j
      congr 1
      ring
    · simp only [cs,hh,one_ne_zero,if_false,C,constants,List.map_ofFn,Function.comp_def,trigRational,factorialCoeff]
      congr 1
      funext j
      congr 1
      ring
  have H := trigCore_accuracy p d L N (by dsimp [d]; omega) hL r v hr hv' hv
  change |decode p (trigCore p d n v cs)-(if d=0 then Real.cos r else Real.sin r)| ≤
    ((n:ℝ)*(2+3*B)+B+1)*ε+2*factorialCoeff 4 L*(1/2:ℝ)^N at H
  have He : |P-2*Real.pi| ≤ ε := by rw [abs_of_nonpos (sub_nonpos.mpr hEnc.1)]; linarith [hEnc.2]
  have Hp (a : ℝ) : (|a|/P+1)*|P-2*Real.pi| ≤ (|a|+1)*ε := by
    apply mul_le_mul _ He (abs_nonneg _) (by positivity)
    exact add_le_add_left (div_le_self (abs_nonneg _) hP₀) _
  have hTr : |(if d=0 then Real.cos r else Real.sin r) -
    (if d=0 then Real.cos ideal else Real.sin ideal)| ≤ |ideal-decode p θ|+(|decode p θ|+1)*ε := by
    split_ifs with h
    · rw [abs_sub_comm]
      exact hPhase.2.1.trans (add_le_add_right (Hp _) _)
    · rw [abs_sub_comm]
      exact hPhase.2.2.trans (add_le_add_right (Hp _) _)
  let a := trigCore p d n v cs
  let b := if d=0 then Real.cos ideal else Real.sin ideal
  have hSum : |decode p a-b| ≤
      ((n:ℝ)*(2+3*B)+B+|decode p θ|+2)*ε+2*factorialCoeff 4 L*(1/2:ℝ)^N+|ideal-decode p θ| := by
    let R := if d=0 then Real.cos r else Real.sin r
    have E : decode p a-b = (decode p a-R)+(R-b) := by ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    change |decode p a-R| ≤ _ at H
    change |R-b| ≤ _ at hTr
    nlinarith [H,hTr]
  have eqA : signedTrig p C k θ = if (k/2)%2=0 then a else -a := by
    unfold signedTrig a trigCore v w d
    rw [hc]
    by_cases h : k%2=0 <;> simp [h,d]
  rw [eqA]
  change |decode p (if (k/2)%2=0 then a else -a)-(-1:ℝ)^(k/2)*b| ≤ _
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases he : (k/2)%2=0
  · simpa [he] using hSum
  · have he' : (k/2)%2=1 := by omega
    rw [if_neg he,he',pow_one,decode_neg,neg_one_mul,neg_sub_neg,abs_sub_comm]
    exact hSum

end HermiteIntegerEvaluator

namespace HermiteIntegerEvaluator
theorem decoded_low_polynomial (q p N K k : ℕ) (γ : ℝ)
    (u : ℤ) (U R : ℝ) (hu : |decode p u| ≤ 1) (hU : |U| ≤ 1)
    (hR : ((List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)).map abs).sum ≤ R) :
    |decode p (horner p u ((constants q p N K γ).lowCoefficients k)) -
      ∑ j ∈ Finset.range (k+1), realLowCoefficient k j * U^j| ≤
      ((k:ℝ)+1)*(2*(scale p:ℝ)⁻¹ + R*|decode p u-U|) := by
  let L : List ℝ := List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)
  have hc : (constants q p N K γ).lowCoefficients k = L.map (encode p) := by
    simp only [constants,Polynomial.natDegree_hermite,L,List.map_ofFn]
    rfl
  have H := horner_accuracy p u U R hu hU L hR
  have HS : realHorner U L = ∑ j ∈ Finset.range (k+1), realLowCoefficient k j * U^j := by
    unfold L
    rw [realHorner_coefficients]
    exact Fin.sum_univ_eq_sum_range (fun j => realLowCoefficient k j * U^j) _
  rw [hc,← HS]
  simpa only [L,List.length_ofFn,Nat.cast_succ] using H

theorem finite_low_coefficient_sum (K : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k < K,
      ((List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)).map abs).sum ≤ R := by
  let f (k : ℕ) := ((List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)).map abs).sum
  have H (k : ℕ) : 0 ≤ f k := by
    unfold f
    exact List.sum_nonneg (by intro a ha; exact (List.mem_map.mp ha).choose_spec.2 ▸ abs_nonneg _)
  refine ⟨∑ k ∈ Finset.range K, f k,Finset.sum_nonneg (fun _ _ => H _),?_⟩
  intro k hk
  exact Finset.single_le_sum (f := f) (fun _ _ => H _) (Finset.mem_range.mpr hk)

theorem decoded_low_exponential (q p L N K : ℕ) (γ : ℝ) (argument : ℤ)
    (v : ℝ) (hv : |v| ≤ 1) (ha : |decode p argument| ≤ 1)
    (hL : (2:ℝ)*(K+1) ≤ L) :
    let n := L+N
    let C := (n:ℝ)*Real.exp (K+1)
    |decode p (horner p argument ((constants q p n K γ).expCoefficients)) -
      Real.exp ((K+1)*v)| ≤
      n*(2*(scale p:ℝ)⁻¹+C*|decode p argument-v|) +
      2*factorialCoeff (K+1) L*(1/2:ℝ)^N := by
  intro n C
  let M : ℝ := K+1
  let c (j : ℕ) : ℝ := M^j / (j.factorial:ℝ)
  let A : List ℝ := List.ofFn (fun j : Fin n => c j.val)
  have he : (constants q p n K γ).expCoefficients = A.map (encode p) := by
    simp only [constants,A,c,M,List.map_ofFn,Nat.cast_add,Nat.cast_one,Function.comp_apply]
    rfl
  have hc (j : ℕ) : |c j| ≤ Real.exp M := by
    have H : 0 ≤ c j := by dsimp [c,M]; positivity
    rw [abs_of_nonneg H]
    exact abs_factorialCoeff_exp M (by dsimp [M]; positivity) j
  have hb : (A.map abs).sum ≤ C := by
    rw [show A.map abs = List.ofFn (fun j : Fin n => |c j.val|) by
      simp only [A,List.map_ofFn,Function.comp_apply]; rfl,List.sum_ofFn]
    exact (Finset.sum_le_sum (fun j _ => hc j.val)).trans_eq (by simp [C,M])
  have H := horner_accuracy p argument v C ha hv A hb
  have HS : realHorner v A = ∑ j ∈ Finset.range n, (M*v)^j/(j.factorial:ℝ) := by
    unfold A
    rw [realHorner_coefficients]
    calc
      _ = ∑ j ∈ Finset.range n, c j*v^j := Fin.sum_univ_eq_sum_range (fun j => c j*v^j) _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [c,mul_pow,div_mul_eq_mul_div]
  rw [HS] at H
  have hMv : |M*v| ≤ M := by
    have hM : 0 ≤ M := by dsimp [M]; positivity
    rw [abs_mul,abs_of_nonneg hM]
    simpa using mul_le_mul_of_nonneg_left hv hM
  have HT := oscillator_exp_taylor M (M*v) hMv L N hL
  rw [abs_sub_comm] at HT
  change _ ≤ (n:ℝ)*(2*(scale p:ℝ)⁻¹+C*|decode p argument-v|) + _ 
  rw [he, show decode p (horner p argument (A.map (encode p)))-Real.exp ((K+1)*v) =
    (decode p (horner p argument (A.map (encode p))) -
      ∑ j ∈ Finset.range n, (M*v)^j/(j.factorial:ℝ)) +
    ((∑ j ∈ Finset.range n, (M*v)^j/(j.factorial:ℝ)) - Real.exp ((K+1)*v)) by ring]
  exact (abs_add_le ..).trans (add_le_add (by simpa only [A,List.length_ofFn] using H) HT)

end HermiteIntegerEvaluator


set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem scaled_mul_magnitude (p : ℕ) (u v : ℤ)
    (hu : u.natAbs ≤ (scale p).natAbs) :
    (multiply p u v).natAbs ≤ v.natAbs + 1 := by
  have hP : 0 < (scale p).natAbs := Int.natAbs_pos.mpr (scale_pos p).ne'
  unfold multiply
  rw [Int.natAbs_ediv,Int.natAbs_mul]
  have h := Nat.mul_le_mul_right v.natAbs hu
  have hdiv := Nat.div_le_div_right (c := (scale p).natAbs) h
  rw [Nat.mul_div_cancel_left _ hP] at hdiv
  split_ifs <;> omega

theorem horner_magnitude (p : ℕ) (u : ℤ) (hu : u.natAbs ≤ (scale p).natAbs)
    (coeffs : List ℤ) :
    (horner p u coeffs).natAbs ≤ (coeffs.map Int.natAbs).sum + coeffs.length := by
  induction coeffs with
  | nil => simp [horner]
  | cons a as ih =>
    rw [horner,List.map_cons,List.sum_cons,List.length_cons]
    have H := Int.natAbs_add_le a (multiply p u (horner p u as))
    have J := scaled_mul_magnitude p u (horner p u as) hu
    omega

end HermiteIntegerEvaluator


set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem encoded_word_magnitude (p : ℕ) (u : ℝ) :
    ((encode p u).natAbs:ℝ) ≤ (scale p:ℝ)*|u|+1 := by
  let Q : ℝ := scale p
  let a := encode p u
  have H := decode_encode_abs_error p u
  have hQ : 0 < Q := by unfold Q; exact_mod_cast scale_pos p
  have E : Q*|decode p a-u| = |(a:ℝ)-Q*u| := by
    change Q*|(a:ℝ)/Q-u| = _
    calc
      _ = |Q*((a:ℝ)/Q-u)| := by rw [abs_mul,abs_of_pos hQ]
      _ = _ := by congr 1; field_simp [hQ.ne']
  have T := mul_le_mul_of_nonneg_left H hQ.le
  change Q*|decode p a-u| ≤ Q*Q⁻¹ at T
  rw [E,mul_inv_cancel₀ hQ.ne'] at T
  have E₂ : ((a.natAbs:ℕ):ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs]
    simp
  rw [show encode p u = a from rfl,E₂,
    show (a:ℝ) = ((a:ℝ)-Q*u)+Q*u by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos hQ]
  linarith

theorem encoded_list_magnitude (p : ℕ) (as : List ℝ) :
    (((as.map (fun x => (encode p x).natAbs)).sum:ℕ):ℝ) ≤
      (scale p:ℝ)*(as.map abs).sum+as.length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,Nat.cast_add]
    linarith [encoded_word_magnitude p a]

theorem encoded_horner_magnitude (p : ℕ) (u : ℤ)
    (hu : u.natAbs ≤ (scale p).natAbs) (as : List ℝ) :
    (((horner p u (as.map (encode p))).natAbs:ℕ):ℝ) ≤
      (scale p:ℝ)*(as.map abs).sum+2*as.length := by
  have H := horner_magnitude p u hu (as.map (encode p))
  have J : (((horner p u (as.map (encode p))).natAbs:ℕ):ℝ) ≤
      (((as.map (fun x => (encode p x).natAbs)).sum:ℕ):ℝ)+as.length := by
    rw [List.map_map,List.length_map] at H
    exact_mod_cast H
  linarith [encoded_list_magnitude p as]

end HermiteIntegerEvaluator

open HermiteIntegerEvaluator

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decode_nonneg_iff (p : ℕ) (n : ℤ) : 0 ≤ decode p n ↔ 0 ≤ n := by
  have H : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  unfold decode
  rw [le_div_iff₀ H,zero_mul]
  exact_mod_cast Iff.rfl (a := 0 ≤ n)

theorem decode_pos_iff (p : ℕ) (n : ℤ) : 0 < decode p n ↔ 0 < n := by
  have H : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  unfold decode
  rw [lt_div_iff₀ H,zero_mul]
  exact_mod_cast Iff.rfl (a := 0 < n)

theorem decoded_sqrt_abs_error (p : ℕ) (w : ℤ) (hw : 0 ≤ w) :
    |decode p (squareRoot p w)-Real.sqrt (decode p w)| ≤ (scale p:ℝ)⁻¹ := by
  obtain ⟨hl,hu⟩ := decode_sqrt_error p w hw
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem decoded_bulk_denominator (p : ℕ) (d g : ℤ) (D G : ℝ)
    (hd : 1/2 ≤ decode p d) (hg : 9/25 ≤ decode p g) (hD : 1/2 ≤ D) (hG : 2/5 ≤ G)
    (he : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let w := multiply p d g
    let s := squareRoot p w
    let S := Real.sqrt (D*G)
    0 ≤ w ∧ 0 < s ∧ 1/3 ≤ decode p s ∧ 1/3 ≤ S ∧
      |decode p s-S| ≤ 4*(scale p:ℝ)⁻¹ +
        3*(|decode p d| * |decode p g-G|+|G| * |decode p d-D|) := by
  intro w s S
  let e := (scale p:ℝ)⁻¹
  have hwr : |decode p w-decode p d*decode p g| ≤ e := decode_mul_error _ _ _
  have hMul : (9/50:ℝ) ≤ decode p d*decode p g := by
    calc
      _ = (1/2:ℝ)*(9/25) := by norm_num
      _ ≤ _ := mul_le_mul hd hg (by norm_num) (by linarith)
  have hw : (17/100:ℝ) ≤ decode p w := by
    have H := (abs_le.mp hwr).1
    dsimp [e] at H
    linarith
  have hwi : 0 ≤ w := (decode_nonneg_iff p w).mp (by linarith)
  have hsqrt := decoded_sqrt_abs_error p w hwi
  have hA : (2/5:ℝ) ≤ Real.sqrt (decode p w) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hS0 : (1/5:ℝ) ≤ D*G := by
    calc
      _ = (1/2:ℝ)*(2/5) := by norm_num
      _ ≤ _ := mul_le_mul hD hG (by norm_num) (by linarith)
  have hS : 1/3 ≤ S := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs : 1/3 ≤ decode p s := by
    have H := (abs_le.mp hsqrt).1
    linarith
  have hsi : 0 < s := (decode_pos_iff p s).mp (by linarith [hs])
  refine ⟨hwi,hsi,hs,hS,?_⟩
  have hProd := oscillator_mul_stability (decode p d) (decode p g) D G
  have hTotal : |D*G-decode p w| ≤ e +
      (|decode p d| * |decode p g-G|+|G| * |decode p d-D|) := by
    rw [abs_sub_comm,show decode p w-D*G =
      (decode p w-decode p d*decode p g)+(decode p d*decode p g-D*G) by ring]
    exact (abs_add_le ..).trans (add_le_add hwr hProd)
  have hRoot := oscillator_sqrt_stability (D*G) (decode p w) (1/3) (by norm_num)
    (by nlinarith) (by linarith)
  change |S-Real.sqrt (decode p w)| ≤ _ at hRoot
  rw [abs_sub_comm] at hRoot
  have H := div_le_div_of_nonneg_right hTotal (by norm_num : (0:ℝ) ≤ 1/3)
  rw [show decode p s-S = (decode p s-Real.sqrt (decode p w))+
    (Real.sqrt (decode p w)-S) by ring]
  exact (abs_add_le ..).trans (by dsimp [e] at H; linarith)

end HermiteIntegerEvaluator

open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
set_option autoImplicit false
namespace HermiteIntegerEvaluator

theorem exact_degree_lambda (p k : ℕ) (hp : 1 ≤ p) :
    decode p ((2*(k:ℤ)+1)*(scale p/2)) = bulkLambda k := by
  obtain ⟨p',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have he : scale (p'+1) = scale p'*2 := by simp [scale,pow_succ]
  have hdiv : scale (p'+1)/2 = scale p' := by rw [he]; omega
  have hn : (scale p':ℝ) ≠ 0 := by
    have H : (0:ℝ) < scale p' := by exact_mod_cast scale_pos p'
    exact H.ne'
  unfold decode bulkLambda
  rw [hdiv,he]
  push_cast
  field_simp [hn]
  <;> ring

private theorem grid_spacing_bound (q : ℕ) : gridSpacing (2^q) ≤ 4 := by
  unfold gridSpacing
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have h₀ : (1:ℝ) ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  exact (div_le_self (by positivity) h₀).trans (by linarith [Real.pi_lt_four])

private theorem grid_offset_bound (q : ℕ) (z : Qubits q) :
    |(bitsValue z:ℝ)-(2^(q-1):ℕ)| ≤ (2:ℝ)^q := by
  have h₀ : bitsValue z < 2^q := by
    have h := (bitsEquivFin q z).isLt
    simpa only [bitsEquivFin_apply,bitsValue,bitsToNat] using h
  have h₁ : 2^(q-1) ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h₂ : (bitsValue z:ℝ) ≤ (2:ℝ)^q := by exact_mod_cast h₀.le
  have h₃ : ((2^(q-1):ℕ):ℝ) ≤ (2:ℝ)^q := by exact_mod_cast h₁
  apply abs_le.mpr
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) (bitsValue z)),
    Nat.cast_nonneg (α := ℝ) (2^(q-1))]

theorem scalar_grid_word_error (q p : ℕ) (z : Qubits q) :
    let j := bitsValue z
    let xW := ((j:ℤ)-(2^(q-1):ℕ))*encode p (gridSpacing (2^q))
    |decode p xW-scalarGrid z| ≤ (2:ℝ)^q*(scale p:ℝ)⁻¹ := by
  intro j xW
  let c : ℝ := ((2^(q-1):ℕ):ℝ)
  let d := gridSpacing (2^q)
  have Ex : scalarGrid z = ((j:ℝ)-c)*d := by
    unfold scalarGrid c d j gridSpacing
    push_cast
    rfl
  have Ew : decode p xW = ((j:ℝ)-c)*decode p (encode p d) := by
    unfold decode xW c d
    push_cast
    ring
  rw [Ex,Ew,← mul_sub,abs_mul]
  exact mul_le_mul (grid_offset_bound q z) (decode_encode_abs_error p d)
    (abs_nonneg _) (by positivity)

theorem scalar_grid_range (q : ℕ) (z : Qubits q) :
    |scalarGrid z| ≤ 4*(2:ℝ)^q := by
  let c : ℝ := ((2^(q-1):ℕ):ℝ)
  let d := gridSpacing (2^q)
  have Ex : scalarGrid z = ((bitsValue z:ℝ)-c)*d := by
    unfold scalarGrid c d gridSpacing
    push_cast
    rfl
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  rw [Ex,abs_mul,abs_of_nonneg hd,mul_comm 4]
  exact mul_le_mul (grid_offset_bound q z) (grid_spacing_bound q)
    hd (by positivity)

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable def clippedU (u : ℝ) : ℝ := max (-(9/10)) (min (9/10) u)

noncomputable def windowU (u : ℝ) : ℝ := 1-ramp ((100*u^2-64)/17)

noncomputable def parityTrig (k : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^(k/2)*(if k%2=0 then Real.cos x else Real.sin x)

private theorem clippedU_bound (u : ℝ) : |clippedU u| ≤ 9/10 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem clippedU_in (u : ℝ) (hu : |u| ≤ 9/10) : clippedU u=u := by
  have H := abs_le.mp hu
  simp [clippedU,min_eq_right H.2,max_eq_right H.1]

private theorem clippedU_out (u : ℝ) (hu : ¬|u| ≤ 9/10) : (clippedU u)^2 = (9/10)^2 := by
  have H : u < -(9/10) ∨ 9/10 < u := by
    by_contra! h
    exact hu (abs_le.mpr ⟨h.1,h.2⟩)
  rcases H with h|h
  · have E : clippedU u = -(9/10) := by
      unfold clippedU
      rw [min_eq_right (by linarith),max_eq_left h.le]
    rw [E]
    ring
  · unfold clippedU
    rw [min_eq_left h.le,max_eq_right (by norm_num)]

private theorem ramp_one (u : ℝ) (hu : 1 ≤ u) : ramp u=1 := by
  unfold ramp posPow
  simp only [if_pos (show 0 ≤ u by linarith),if_pos (sub_nonneg.mpr hu)]
  ring

private theorem windowU_out (u : ℝ) (hu : 9/10 ≤ |u|) : windowU u=0 := by
  have H : (9/10:ℝ)^2 ≤ u^2 := by simpa using
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) hu 2)
  unfold windowU
  rw [ramp_one _ (by linarith),sub_self]

private theorem windowU_clipped (u : ℝ) : windowU (clippedU u) = windowU u := by
  by_cases hu : |u| ≤ 9/10
  · rw [clippedU_in u hu]
  · rw [windowU_out u (le_of_not_ge hu)]
    have H := clippedU_out u hu
    unfold windowU
    rw [H]
    have E : ((100*(9/10:ℝ)^2-64)/17) = 1 := by norm_num
    rw [E,ramp_one _ le_rfl,sub_self]

private theorem bulk_polar_exp_real (k : ℕ) (θ : ℝ) :
    (Complex.exp (-(θ:ℂ)*Complex.I)*bulkPolar k).re = parityTrig k θ := by
  let c : ℝ := (-1)^(k/2)
  have hc : ((-1:ℂ)^(k/2)) = (c:ℂ) := by simp [c,Complex.ofReal_pow]
  unfold bulkPolar
  rw [show (↑(-1:ℝ):ℂ)^(k/2) = (c:ℂ) by push_cast; exact hc]
  change _ = c*(if k%2=0 then Real.cos θ else Real.sin θ)
  by_cases hk : k%2=0
  · simp [hk,Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg,mul_comm]
  · simp [hk,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,Real.sin_neg]
    ring

theorem oscillator_profile_normalized (K k : ℕ) (x : ℝ) :
    let lam := bulkLambda k
    let d := Real.sqrt lam
    let u := clippedU (x/(2*d))
    let g := Real.sqrt (1-u^2)
    let θ := lam*(u*g+Real.arcsin u)
    bulkProfile K k x = windowU u*(if k<K then section5_hermite_wave k (2*d*u)
      else parityTrig k θ/Real.sqrt (d*g)) := by
  intro lam d u g θ
  have hlam : 0 < lam := by unfold lam bulkLambda; positivity
  have hd : 0 < d := Real.sqrt_pos.mpr hlam
  have hdsq : d^2 = lam := Real.sq_sqrt hlam.le
  let v := x/(2*d)
  have hx : x = 2*d*v := by dsimp [v]; field_simp [hd.ne'] <;> ring
  have eWin : bulkWindow k x = windowU v := by
    unfold bulkWindow cutoff windowU
    congr 2
    dsimp [v]
    change (x^2-((8/5)*d)^2) / (((9/5)*d)^2-((8/5)*d)^2) =
      (100*(x/(2*d))^2-64)/17
    have H : ((9/5)*d)^2-((8/5)*d)^2 = (17/25)*d^2 := by ring
    rw [H]
    field_simp [hd.ne']
    <;> ring
  unfold bulkProfile
  rw [eWin,← windowU_clipped v]
  by_cases hv : |v| ≤ 9/10
  · have hv' : u = v := clippedU_in v hv
    have xU : x=2*d*u := hx.trans (congrArg (fun t => 2*d*t) hv'.symm)
    have hP : bulkP lam x = d*g := by
      unfold bulkP
      rw [xU,show lam-(2*d*u)^2/4 = lam*(1-u^2) by rw [← hdsq]; ring,
        Real.sqrt_mul hlam.le]
    have hTheta : bulkAngle lam x = θ := by
      unfold bulkAngle
      rw [hP,show x/(2*Real.sqrt lam) = u from hv'.symm]
      change x/2*(d*g)+lam*Real.arcsin u = lam*(u*g+Real.arcsin u)
      rw [xU,← hdsq]
      ring
    change windowU u*(if k<K then section5_hermite_wave k x else bulkTrial k x) = _
    rw [← xU]
    unfold bulkTrial
    rw [hTheta,hP,bulk_polar_exp_real]
  · have hzero : windowU u=0 := by
      change windowU (clippedU v) = 0
      rw [windowU_clipped,windowU_out v (le_of_not_ge hv)]
    change windowU u*(if k<K then section5_hermite_wave k x else bulkTrial k x) = _
    rw [hzero,zero_mul,zero_mul]


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem hermite_degree_width (q k : ℕ) (hq : 4 ≤ q) (hk : k+1 ≤ 2^(q-4)) :
    (q+(k+1).log2)/2+2 ≤ q := by
  have H := Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)
  rw [← Nat.log2_eq_log_two] at H
  have H' := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (H.trans hk)
  omega

theorem packet_scale_bound (q w : ℕ) (hw : w ≤ q) (γ : ℝ) (hγ : 0 ≤ γ) :
    |γ*Real.sqrt ((2:ℝ)^w*gridSpacing (2^q))| ≤ 2*γ*(2:ℝ)^q := by
  have hQ : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  have hc : (2:ℝ)^w ≤ (2:ℝ)^q := pow_le_pow_right₀ (by norm_num) hw
  have hG : gridSpacing (2^q) ≤ 4 := by
    unfold gridSpacing
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (div_le_self (by positivity) hQ).trans (by linarith [Real.pi_lt_four])
  have hs : Real.sqrt ((2:ℝ)^w*gridSpacing (2^q)) ≤ 2*(2:ℝ)^q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have H := mul_le_mul hc hG (Real.sqrt_nonneg _) (by positivity)
    have J := mul_le_mul_of_nonneg_right hQ (show 0 ≤ (2:ℝ)^q by positivity)
    nlinarith
  rw [abs_mul,abs_of_nonneg hγ,abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [mul_assoc,mul_left_comm γ] using mul_le_mul_of_nonneg_left hs hγ

theorem normalized_bulk_angle_abs (u : ℝ) (hu : |u| ≤ 9/10) :
    |u*Real.sqrt (1-u^2)+Real.arcsin u| ≤ 3 := by
  have hG : |Real.sqrt (1-u^2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg u])
  have hA : |Real.arcsin u| ≤ 2 := by
    apply abs_le.mpr
    exact ⟨by linarith [Real.neg_pi_div_two_le_arcsin u, Real.pi_lt_four],
      by linarith [Real.arcsin_le_pi_div_two u, Real.pi_lt_four]⟩
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have H := mul_le_mul hu hG (abs_nonneg _) (by norm_num)
  linarith

theorem normalized_bulk_quotient_abs (k : ℕ) (lam D u : ℝ) (hD : 1/2 ≤ D) (hu : |u| ≤ 9/10) :
    |parityTrig k (lam*(u*Real.sqrt (1-u^2)+Real.arcsin u))/Real.sqrt (D*Real.sqrt (1-u^2))| ≤ 3 := by
  let G := Real.sqrt (1-u^2)
  have hG : 2/5 ≤ G := by
    have H : u^2 ≤ (9/10:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hS : 1/3 ≤ Real.sqrt (D*G) := by
    have H := mul_le_mul hD hG (by norm_num) (by linarith)
    exact Real.le_sqrt_of_sq_le (by linarith)
  have HS : 0 < Real.sqrt (D*G) := by linarith
  rw [abs_div,abs_of_pos HS]
  apply (div_le_iff₀ HS).mpr
  have H (x : ℝ) : |parityTrig k x| ≤ 1 := by
    unfold parityTrig
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    split_ifs
    · exact Real.abs_cos_le_one x
    · exact Real.abs_sin_le_one x
  exact (H _).trans (by linarith)

end HermiteIntegerEvaluator


set_option autoImplicit false
set_option linter.all false

namespace HermiteIntegerEvaluator

private theorem floor_enclosure (p : ℕ) {a R : ℝ} (h : |a| ≤ R) :
    ((encode p a).natAbs:ℝ) ≤ (scale p:ℝ)*R+1 := by
  have hp : (0:ℝ) ≤ scale p := by exact_mod_cast (scale_pos p).le
  exact (encoded_word_magnitude p a).trans (add_le_add_left (mul_le_mul_of_nonneg_left h hp) 1)

private theorem arctan_coefficient_enclosure (j : ℕ) :
    |(-1:ℝ)^j/(2*(j:ℝ)+1)| ≤ 1 := by
  rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity)]
  exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) j])

theorem analytic_word_coefficient_enclosures (q p n K : ℕ) (γ : ℝ) :
    let C := constants q p n K γ
    (∀ a ∈ C.arctanCoefficients, (a.natAbs:ℝ) ≤ (scale p:ℝ)+1) ∧
    (∀ a ∈ C.cosCoefficients, (a.natAbs:ℝ) ≤ (scale p:ℝ)*Real.exp 4+1) ∧
    (∀ a ∈ C.sinCoefficients, (a.natAbs:ℝ) ≤ (scale p:ℝ)*Real.exp 4+1) ∧
    (∀ a ∈ C.expCoefficients, (a.natAbs:ℝ) ≤ (scale p:ℝ)*Real.exp (K+1)+1) := by
  intro C
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    simp only [C,constants,List.mem_ofFn] at ha
    obtain ⟨i,rfl⟩ := ha
    simpa only [mul_one] using floor_enclosure p (arctan_coefficient_enclosure i.val)
  · intro a ha
    simp only [C,constants,List.mem_ofFn] at ha
    obtain ⟨i,rfl⟩ := ha
    apply floor_enclosure p
    have H := abs_trigRational 0 i.val
    simpa only [trigRational,factorialCoeff,Nat.add_zero,mul_div_assoc] using H
  · intro a ha
    simp only [C,constants,List.mem_ofFn] at ha
    obtain ⟨i,rfl⟩ := ha
    apply floor_enclosure p
    have H := abs_trigRational 1 i.val
    simpa only [trigRational,factorialCoeff,mul_div_assoc] using H
  · intro a ha
    simp only [C,constants,List.mem_ofFn] at ha
    obtain ⟨i,rfl⟩ := ha
    apply floor_enclosure p
    rw [abs_of_nonneg (by positivity)]
    simpa only [factorialCoeff,Nat.cast_succ] using abs_factorialCoeff_exp (K+1) (by positivity) i.val

theorem word_coefficient_sum_bound (as : List ℤ) (H : ℕ)
    (h : ∀ a ∈ as, a.natAbs ≤ H) : (as.map Int.natAbs).sum ≤ as.length*H := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h a (by simp))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))).trans_eq (Nat.add_comm _ _)

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator

set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem widthThreshold_magnitude (q w : ℕ) (hw : w ≤ q) :
    (widthThreshold q w).natAbs ≤ 2^q := by
  let e := 2*(w-2)-q
  have H : e ≤ q := by unfold e; omega
  have HP : 2^e ≤ 2^q := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) H
  have HP₀ : 0 < (2^e:ℕ) := by positivity
  have E : widthThreshold q w = ((2^e-1:ℕ):ℤ) := by
    unfold widthThreshold
    rw [Nat.cast_sub (show 1 ≤ 2^e by omega),Nat.cast_one]
  rw [E,Int.natAbs_natCast]
  omega

theorem tag_width_guards (m q K k j : ℕ) (H : ℕ)
    (hH : 4*H+2 < 2^m) (hH₀ : 1 ≤ H) (hQ : 2^q ≤ H)
    (hK : K ≤ H) (hk : k < 2^q) (hj : j < 2^q) :
    2 < 2^m ∧ (j:ℤ).natAbs+(2^(q-1):ℤ).natAbs < 2^m ∧ 2*k+1 < 2^m ∧ k+K < 2^m ∧
      ∀ w ≤ q, k+(widthThreshold q w).natAbs < 2^m := by
  have Hq : (2^(q-1):ℕ) ≤ 2^q := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by omega)
  have he : (2^(q-1):ℤ).natAbs = 2^(q-1) := by simp
  rw [Int.natAbs_natCast,he]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro w hw
  have HW := widthThreshold_magnitude q w hw
  omega

end HermiteArithmeticTrace


open QAlgorithms QuantumLTF.Example HermiteArithmeticTrace

set_option autoImplicit false
set_option linter.all false

namespace HermiteIntegerEvaluator

private theorem abs_entry_le_sum (xs : List ℝ) (x : ℝ) (hx : x ∈ xs) :
    |x| ≤ (xs.map abs).sum := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have H : 0 ≤ (xs.map abs).sum :=
      List.sum_nonneg (by intro r hr; obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr; exact abs_nonneg _)
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · linarith
    · linarith [ih hx,abs_nonneg a]

private theorem grid_step_abs_bound (q : ℕ) : |gridSpacing (2^q)| ≤ 4 := by
  unfold gridSpacing
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  have E : (1:ℝ) ≤ ((2^q:ℕ):ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
  exact (div_le_self (by positivity) E).trans (by linarith [Real.pi_lt_four])

theorem uniform_constant_envelope (K : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ M : ℕ, 100 ≤ M ∧ ∀ q p n : ℕ,
      let H := M*(2^p)*(2^q)*(n+1)
      ConstantEnvelope H K q (constants q p n K γ) ∧ (scale p).natAbs ≤ H ∧ n+1 ≤ H := by
  obtain ⟨R,hR,hLow⟩ := finite_low_coefficient_sum K
  let W : ℝ := 101+(K:ℝ)+R+2*γ+Real.exp 4+Real.exp (K+1)
  obtain ⟨M,hM⟩ := exists_nat_ge W
  have hW : (101:ℝ)+K ≤ W :=
    by dsimp [W]; linarith [Real.exp_pos (4:ℝ),Real.exp_pos ((K:ℝ)+1)]
  have M100 : 100 ≤ M := by
    have H : (100:ℝ) ≤ M := by linarith
    exact_mod_cast H
  have MK : K+1 ≤ M := by
    have H : (K:ℝ)+1 ≤ M := by linarith
    exact_mod_cast H
  refine ⟨M,M100,?_⟩
  intro q p n H
  let C := constants q p n K γ
  have Bp : 1 ≤ (2^p:ℕ) := one_le_pow₀ (by decide)
  have Bq : 1 ≤ (2^q:ℕ) := one_le_pow₀ (by decide)
  have bM : 1 ≤ M := by omega
  have bN : 1 ≤ n+1 := by omega
  have hQ : (scale p).natAbs = 2^p := by
    simp [scale,Int.natAbs_pow]
  have ML : M ≤ H := by
    simpa only [one_mul,mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) Bp) Bq) bN
  have hZ : (2^q:ℕ) ≤ H := by
    simpa only [one_mul,mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bM Bp) (le_refl (2^q))) bN
  have hS : (2^p:ℕ) ≤ H := by
    simpa only [one_mul,mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bM (le_refl (2^p))) Bq) bN
  have hN : n+1 ≤ H := by
    simpa only [one_mul,mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bM Bp) Bq) (le_refl (n+1))
  have A : (scale p:ℝ) = (2^p:ℕ) := by
    have E : (scale p).natAbs = 2^p := hQ
    have E' : ((scale p).natAbs:ℤ) = scale p := by simp [abs_of_nonneg (scale_pos p).le]
    exact_mod_cast (show scale p = ((2^p:ℕ):ℤ) from E'.symm.trans (congrArg (fun x : ℕ => (x:ℤ)) E))
  have hUnit : (1:ℝ) ≤ scale p := by rw [A]; exact_mod_cast Bp
  have zUnit : (1:ℝ) ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  have mulBound {a : ℕ} (R₀ : ℝ)
      (hR₀ : 0 ≤ R₀) (hRM : R₀+1 ≤ M)
      (ha : (a:ℝ) ≤ (scale p:ℝ)*R₀+1) : a ≤ H := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (scale p:ℝ)*R₀+1 := ha
      _ ≤ (scale p:ℝ)*(R₀+1) := by nlinarith
      _ ≤ (scale p:ℝ)*(M:ℝ) := mul_le_mul_of_nonneg_left hRM (by positivity)
      _ ≤ (H:ℝ) := by
        rw [A]
        exact_mod_cast (show 2^p*M ≤ H by
          rw [Nat.mul_comm]
          simpa only [mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (le_refl (M*2^p)) Bq) bN)
  have hLiteral {a : ℝ} (ha : |a|+1 ≤ M) : (encode p a).natAbs ≤ H :=
    mulBound |a| (abs_nonneg _) ha (encoded_word_magnitude p a)
  have hpkt (w : ℕ) (hw : w ≤ q) : (C.packetScale w).natAbs ≤ H := by
    have absBound := packet_scale_bound q w hw γ hγ
    have hEn := encoded_word_magnitude p (γ*Real.sqrt ((2:ℝ)^w*gridSpacing (2^q)))
    change ((C.packetScale w).natAbs:ℝ) ≤ _ at hEn
    have J : (C.packetScale w).natAbs ≤ H := by
      apply (Nat.cast_le (α := ℝ)).mp
      have hSz : (1:ℝ) ≤ (scale p:ℝ)*(2:ℝ)^q := by nlinarith
      have E : (2*γ:ℝ)+1 ≤ M := by dsimp [W] at hM; linarith [Real.exp_pos (4:ℝ),Real.exp_pos ((K:ℝ)+1)]
      calc
        _ ≤ (scale p:ℝ)*(2*γ*(2:ℝ)^q)+1 := by
          exact hEn.trans (add_le_add_left (mul_le_mul_of_nonneg_left absBound (by positivity)) 1)
        _ ≤ ((scale p:ℝ)*(2:ℝ)^q)*(2*γ+1) := by nlinarith
        _ ≤ ((scale p:ℝ)*(2:ℝ)^q)*(M:ℝ) := mul_le_mul_of_nonneg_left E (by positivity)
        _ ≤ (H:ℝ) := by
          rw [A, show ((2:ℝ)^q) = ((2^q:ℕ):ℝ) by push_cast; rfl]
          exact_mod_cast (show 2^p*2^q*M ≤ H by
            rw [show (2^p:ℕ)*2^q*M = M*2^p*2^q by ring]
            simpa only [mul_one] using Nat.mul_le_mul_left (M*2^p*2^q) bN)
    exact J
  have hCoeff (j : ℕ) (_hj : j ≤ K) (k : ℕ) (hk : k < K) :
      ((C.lowCoefficients k).getD j 0).natAbs ≤ H := by
    by_cases hj : j < k+1
    · have hJ : |realLowCoefficient k j| ≤ R :=
        (abs_entry_le_sum _ _ (List.mem_ofFn.mpr ⟨⟨j,hj⟩,rfl⟩)).trans (hLow k hk)
      have E := realLowCoefficient_encoded q p n K k j γ hj
      change (C.lowCoefficients k).getD j 0 = _ at E
      rw [E]
      apply hLiteral
      dsimp [W] at hM
      linarith [Real.exp_pos (4:ℝ),Real.exp_pos ((K:ℝ)+1)]
    · have E := realLowCoefficient_outside q p n K k j γ (Nat.le_of_not_gt hj)
      change (C.lowCoefficients k).getD j 0 = 0 at E
      rw [E]
      exact Nat.zero_le _
  have hData := analytic_word_coefficient_enclosures q p n K γ
  refine ⟨⟨M100.trans ML,MK.trans ML,hZ,?_,?_,?_,MK.trans ML,hpkt,hCoeff,?_,?_,?_,?_⟩,hQ ▸ hS,hN⟩
  · apply hLiteral
    have B := grid_step_abs_bound q
    linarith
  · apply hLiteral
    norm_num
    linarith
  · apply hLiteral
    have Hp : |2*Real.pi| < 8 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.pi_lt_four]
    linarith
  · intro a ha
    apply mulBound 1 (by norm_num) (by linarith)
    simpa only [mul_one] using hData.1 a ha
  · intro a ha
    exact mulBound (Real.exp 4) (Real.exp_nonneg _) (by
      dsimp only [W] at hM; linarith [Real.exp_pos ((K:ℝ)+1)]) (hData.2.1 a ha)
  · intro a ha
    exact mulBound (Real.exp 4) (Real.exp_nonneg _) (by
      dsimp only [W] at hM; linarith [Real.exp_pos ((K:ℝ)+1)]) (hData.2.2.1 a ha)
  · intro a ha
    exact mulBound (Real.exp (K+1)) (Real.exp_nonneg _) (by
      dsimp only [W] at hM; linarith [Real.exp_pos (4:ℝ)]) (hData.2.2.2 a ha)

end HermiteIntegerEvaluator

open HermiteIntegerEvaluator

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_bulk_quotient (p : ℕ) (trig denom : ℤ) (y D : ℝ)
    (hy : |y| ≤ 1) (hD : 1/3 ≤ D) (hd : 1/3 ≤ decode p denom) :
    |decode p (ratio p trig denom)-y/D| ≤ (scale p:ℝ)⁻¹ +
      3 * |decode p trig-y|+9 * |decode p denom-D| := by
  have hp := (decode_pos_iff p denom).mp (by linarith)
  have he := decode_ratio_error p trig denom hp
  have H := oscillator_div_stability (decode p trig) (decode p denom) y D (1/3)
    (by norm_num) hd hD
  rw [abs_sub_comm D] at H
  have h := mul_le_mul_of_nonneg_right hy (abs_nonneg (decode p denom-D))
  have H' : |decode p trig/decode p denom-y/D| ≤
      |decode p trig-y| * 3+|y| * |decode p denom-D| * 9 := by
    norm_num [div_eq_mul_inv] at H ⊢
    exact H
  rw [show decode p (ratio p trig denom)-y/D =
    (decode p (ratio p trig denom)-decode p trig/decode p denom)+
      (decode p trig/decode p denom-y/D) by ring]
  exact (abs_add_le ..).trans (by linarith)

theorem decoded_bulk_g_lower (p : ℕ) (u : ℤ) (hu : |decode p u| ≤ 9/10)
    (he : (scale p:ℝ)⁻¹ ≤ 1/100) :
    9/25 ≤ decode p (squareRoot p (scale p-square p u)) := by
  obtain ⟨hb,hg⟩ := decoded_bulk_sqrt_error p u hu
  have H := (abs_le.mp hb).1
  linarith

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_clipped_tag (q p k : ℕ) (z : Qubits q) (hp : 1 ≤ p)
    (he : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let d := squareRoot p lam
    let xW := ((bitsValue z:ℤ)-(2^(q-1):ℕ))*encode p (gridSpacing (2^q))
    let uW := clip (-encode p (9/10)) (encode p (9/10)) (ratio p xW (2*d))
    let D := Real.sqrt (bulkLambda k)
    let U := max (-(9/10:ℝ)) (min (9/10) (scalarGrid z/(2*D)))
    0 ≤ lam ∧ 1/2 ≤ decode p d ∧ |decode p d-D| ≤ (scale p:ℝ)⁻¹ ∧
      |decode p uW| ≤ 9/10 ∧ |decode p uW-U| ≤ 12*(2:ℝ)^q*(scale p:ℝ)⁻¹ := by
  intro lam d xW uW D U
  have E : decode p lam = bulkLambda k := exact_degree_lambda p k hp
  have hl : 0 ≤ lam := (decode_nonneg_iff p lam).mp (by rw [E]; unfold bulkLambda; positivity)
  have hd := decoded_sqrt_abs_error p lam hl
  change |decode p d - Real.sqrt (decode p lam)| ≤ _ at hd
  rw [E] at hd
  have hD : 7/10 ≤ D := Real.le_sqrt_of_sq_le (by unfold bulkLambda; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hd' : 1/2 ≤ decode p d := by linarith [(abs_le.mp hd).1]
  have hu := decoded_input_coordinate p xW d (scalarGrid z) D hd' (by linarith)
  change |decode p uW-U| ≤ _ at hu
  have hx := scalar_grid_word_error q p z
  change |decode p xW-scalarGrid z| ≤ _ at hx
  have hX := scalar_grid_range q z
  have hh : 2*|scalarGrid z| * |decode p d-D| ≤ 8*(2:ℝ)^q*(scale p:ℝ)⁻¹ := by
    have H := mul_le_mul hX hd (abs_nonneg _) (by positivity)
    linarith
  have h1 : (1:ℝ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hε : 0 ≤ (scale p:ℝ)⁻¹ := by have H := scale_pos p; positivity
  have hQ := mul_le_mul_of_nonneg_right h1 hε
  refine ⟨hl,hd',hd,?_,by linarith⟩
  let A := decode p (encode p (9/10))
  have EA : A ≤ 9/10 ∧ 9/10-A < (scale p:ℝ)⁻¹ := decoded_encode_error p _
  have hA : 0 ≤ A := by linarith [EA.2]
  change |decode p (clip (-encode p (9/10)) (encode p (9/10)) (ratio p xW (2*d)))| ≤ _
  rw [decode_clip,decode_neg]
  change |max (-A) (min A (decode p (ratio p xW (2*d))))| ≤ _
  apply abs_le.mpr
  exact ⟨(neg_le_neg EA.1).trans (le_max_left _ _),
    (max_le (by linarith) (min_le_left _ _)).trans EA.1⟩

end HermiteIntegerEvaluator


open HermiteIntegerEvaluator

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_low_argument (p K : ℕ) (lam u : ℤ) (U : ℝ)
    (hLam : 0 ≤ lam) (hK : decode p lam ≤ K)
    (hu : |decode p u| ≤ 9/10) (hU : |U| ≤ 9/10)
    (hp : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let v := -(multiply p lam (square p u))/((K+1:ℕ):ℤ)
    let V := -(decode p lam*U^2)/(K+1)
    |decode p v| ≤ 1 ∧ |V| ≤ 1 ∧
      |decode p v-V| ≤ ((K:ℝ)+2)*(scale p:ℝ)⁻¹+2*K*|decode p u-U| := by
  intro v V
  let ε := (scale p:ℝ)⁻¹
  let S := square p u
  let w := multiply p lam S
  let M := (K:ℝ)+1
  let a := decode p lam
  have hScale : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have ha : 0 ≤ a := by unfold a decode; exact div_nonneg (by exact_mod_cast hLam) hScale.le
  have hM : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hM' : 0 < M := by linarith
  have hA : 0 ≤ a/M ∧ a/M ≤ 1 :=
    ⟨by positivity, (div_le_one hM').mpr (by dsimp [M,a]; linarith)⟩
  have hS0 : 0 ≤ S := by
    change 0 ≤ (u*u)/HermiteIntegerEvaluator.scale p
    exact Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le
  have hw0 : 0 ≤ w := Int.ediv_nonneg (Int.mul_nonneg hLam hS0) (scale_pos p).le
  have hS : decode p S ≤ (decode p u)^2 := by
    have H := (decoded_encode_error p (decode p u*decode p u)).1
    rw [← decode_multiply_round,← pow_two] at H
    exact H
  have hU₂ : U^2 ≤ (9/10:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hU 2
  have hu₂ : (decode p u)^2 ≤ (9/10:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hW : decode p w ≤ a*decode p S := by
    have H := (decoded_encode_error p (a*decode p S)).1
    rw [← decode_multiply_round] at H
    exact H
  have hW0 : 0 ≤ decode p w := by unfold decode; exact div_nonneg (by exact_mod_cast hw0) hScale.le
  have hW' : decode p w/M ≤ (9/10:ℝ)^2 := by
    apply (div_le_iff₀ hM').mpr
    have J := mul_le_mul_of_nonneg_left (hS.trans hu₂) ha
    nlinarith [show a ≤ M by dsimp [a,M]; linarith]
  have E : |decode p v+decode p w/M| ≤ ε := by
    change |decode p (-w/((K+1:ℕ):ℤ))+decode p w/M| ≤ _
    rw [decode_div_const_round _ _ _ (by positivity),decode_neg]
    push_cast
    change |decode p (encode p (-decode p w/M))+decode p w/M| ≤ ε
    simpa only [sub_neg_eq_add,neg_div] using decode_encode_abs_error p (-decode p w/M)
  have Eideal : V = -((a/M)*U^2) := by unfold V a M; ring
  have hV : |V| ≤ 1 := by
    rw [Eideal,abs_neg,abs_mul,abs_of_nonneg hA.1,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ 1*((9/10:ℝ)^2) := mul_le_mul hA.2 hU₂ (sq_nonneg _) zero_le_one
      _ ≤ _ := by norm_num
  have hv : |decode p v| ≤ 1 := by
    have H := div_nonneg hW0 hM'.le
    apply abs_le.mpr
    dsimp [ε] at E
    obtain ⟨lo,hi⟩ := abs_le.mp E
    exact ⟨by linarith,by linarith⟩
  have hSquare : |decode p S-U^2| ≤ ε+2*|decode p u-U| := by
    have hR := decode_mul_error p u u
    change |decode p S-decode p u*decode p u| ≤ ε at hR
    rw [← pow_two] at hR
    rw [show decode p S-U^2 = (decode p S-(decode p u)^2)+
      (decode p u-U)*(decode p u+U) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have H : |decode p u+U| ≤ 2 := (abs_add_le ..).trans (by linarith)
    exact (add_le_add hR (mul_le_mul_of_nonneg_left H (abs_nonneg _))).trans_eq (by ring)
  have hwErr : |decode p w-a*U^2| ≤ ε + a*(ε+2*|decode p u-U|) := by
    have hr := decode_mul_error p lam S
    change |decode p w-a*decode p S| ≤ ε at hr
    rw [show decode p w-a*U^2 = (decode p w-a*decode p S)+a*(decode p S-U^2) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg ha]
    exact add_le_add hr (mul_le_mul_of_nonneg_left hSquare ha)
  have hE : |decode p v-V| ≤ ε+|decode p w-a*U^2|/M := by
    rw [show decode p v-V = (decode p v+decode p w/M)-(decode p w-a*U^2)/M by
      unfold V a M
      ring]
    refine (abs_sub ..).trans ?_
    rw [abs_div,abs_of_pos hM']
    exact add_le_add E le_rfl
  refine ⟨hv,hV,hE.trans ?_⟩
  have hb : |decode p w-a*U^2|/M ≤ |decode p w-a*U^2| := div_le_self (abs_nonneg _) hM
  have hc := mul_le_mul_of_nonneg_right (show a ≤ K from hK)
    (show 0 ≤ ε+2*|decode p u-U| by dsimp [ε]; have := scale_pos p; positivity)
  have hε : 0 ≤ ε := by dsimp [ε]; have := scale_pos p; positivity
  dsimp [ε] at hc hb hwErr hE hε ⊢
  nlinarith only [hb,hwErr,hc,hε]

end HermiteIntegerEvaluator


open Section5Verified.HermiteProposal

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_square_bounds (p : ℕ) (u : ℤ) (hu : |decode p u| ≤ 1) :
    0 ≤ square p u ∧ square p u ≤ scale p := by
  have H := (decoded_encode_error p (decode p u*decode p u)).1
  rw [← decode_multiply_round,← pow_two] at H
  have h : (decode p u)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have H' : decode p (square p u) ≤ 1 := H.trans h
  have S : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have J := (div_le_iff₀ S).mp H'
  rw [one_mul] at J
  exact ⟨Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le,by exact_mod_cast J⟩

theorem high_word_domains (p q N K : ℕ) (γ : ℝ) (u d : ℤ) (D U : ℝ)
    (hu : |decode p u| ≤ 9/10) (hU : |U| ≤ 9/10)
    (hd : 1/2 ≤ decode p d) (hD : 1/2 ≤ D)
    (hp : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let C := constants q p N K γ
    let gArg := scale p-square p u
    let g := squareRoot p gArg
    let t := ratio p u (scale p+g)
    let w := multiply p d g
    let denom := squareRoot p w
    0 ≤ gArg ∧ 0 < scale p+g ∧
      |decode p t| ≤ 9/10 ∧ 0 < C.period ∧ 0 ≤ w ∧ 0 < denom := by
  intro C gArg g t w denom
  have hGa : 0 ≤ gArg := by
    have H := decoded_square_bounds p u (hu.trans (by norm_num))
    change 0 ≤ scale p-square p u
    omega
  have hT := decoded_half_angle_accuracy p u hu hp
  have hg := decoded_bulk_g_lower p u hu hp
  have hG : 2/5 ≤ Real.sqrt (1-U^2) := by
    have H : U^2 ≤ (9/10:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hU 2
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have Hw := decoded_bulk_denominator p d g D (Real.sqrt (1-U^2)) hd hg hD hG hp
  have hP : 0 < C.period := by
    have H := decoded_encode_error p (2*Real.pi)
    have J : 0 < decode p C.period := by
      change 0 < decode p (encode p (2*Real.pi))
      linarith [H.2,Real.pi_gt_three]
    exact (decode_pos_iff p C.period).mp J
  exact ⟨hGa,by unfold g squareRoot; have := scale_pos p; positivity,hT.1,hP,Hw.1,Hw.2.1⟩

theorem phase_trig_word_range (p q N K : ℕ) (γ : ℝ) (θ : ℤ)
    (hp : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let C := constants q p N K γ
    let r := phaseReduce θ C.period
    let v := r/4
    |decode p v| ≤ 1 ∧ |decode p (square p v)| ≤ 1 := by
  intro C r v
  let P := decode p C.period
  have hEnc := decoded_encode_error p (2*Real.pi)
  change P ≤ 2*Real.pi ∧ 2*Real.pi-P < (scale p:ℝ)⁻¹ at hEnc
  have hP₀ : 0 < P := by linarith [hEnc.2,Real.pi_gt_three]
  have hP₁ : P ≤ 7 := by linarith [Real.pi_lt_d2,hEnc.1]
  have hP : 0 < C.period := (decode_pos_iff p C.period).mp hP₀
  have HR := (phaseReduce_accuracy p θ C.period hP 0).1
  change |decode p r| ≤ P/2 at HR
  have hv : |decode p v-decode p r/4| ≤ (scale p:ℝ)⁻¹ := by
    change |decode p (r/4)-decode p r/4| ≤ _
    rw [decode_div_const_round _ _ _ (by norm_num)]
    exact decode_encode_abs_error p _
  have hv' : |decode p v| ≤ 1 := by
    nth_rw 1 [show decode p v = (decode p v-decode p r/4)+decode p r/4 by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  refine ⟨hv',?_⟩
  have H := decoded_square_bounds p v hv'
  rw [abs_of_nonneg ((decode_nonneg_iff p _).mpr H.1),← decoded_scale p]
  exact decode_mono _ H.2

end HermiteIntegerEvaluator


set_option autoImplicit false
set_option linter.all false

namespace HermiteIntegerEvaluator

private theorem floor_sqrt_at_least (p : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b*b ≤ a*scale p) : b ≤ squareRoot p a := by
  have H (v : ℤ) (hv : 0 ≤ v) : (v.toNat:ℤ) = v := Int.toNat_of_nonneg hv
  have E : b.toNat*b.toNat ≤ a.toNat*(scale p).toNat := by
    exact_mod_cast (show (b.toNat:ℤ)*(b.toNat:ℤ) ≤ (a.toNat:ℤ)*((scale p).toNat:ℤ) by
      simpa only [H b hb,H a ha,H (scale p) (scale_pos p).le] using h)
  have J : b.toNat ≤ Nat.sqrt (a.toNat*(scale p).toNat) := Nat.le_sqrt.mpr E
  have J' : (b.toNat:ℤ) ≤ (Nat.sqrt (a.toNat*(scale p).toNat):ℤ) := by exact_mod_cast J
  simpa only [squareRoot,H b hb] using J'

theorem simple_profile_word_domains (p q n K k : ℕ) (γ : ℝ) (x : ℤ)
    (hp : 2 ≤ p) (hε : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let C := constants q p n K γ
    let lam :=  (2*(k:ℤ)+1)*(scale p/2)
    let d := squareRoot p lam
    let u := clip (-C.boundU) C.boundU x
    let rad := scale p-square p u
    let g := squareRoot p rad
    let w := multiply p d g
    0 ≤ C.boundU ∧ 0 < C.period ∧ 0 ≤ rad ∧ 0 ≤ w ∧ 0 < squareRoot p w := by
  intro C lam d u rad g w
  let Q := scale p
  let s := scale (p-2)
  have hQ : 0 < Q := scale_pos p
  have hQreal : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQs : Q = 4*s := by
    change (2:ℤ)^p = 4*2^(p-2)
    nth_rw 1 [show p = 2+(p-2) by omega]
    rw [pow_add]
    norm_num
  have hQ100 : (100:ℤ) ≤ Q := by
    have H := (inv_le_comm₀ hQreal (by norm_num : (0:ℝ) < 1/100)).mp hε
    norm_num at H
    exact_mod_cast H
  have hS : 25 ≤ s := by omega
  have hB : 0 ≤ C.boundU := by
    change 0 ≤ ⌊(Q:ℝ)*(9/10)⌋
    exact Int.floor_nonneg.mpr (by positivity)
  have hP : 0 < C.period := by
    change 0 < ⌊(Q:ℝ)*(2*Real.pi)⌋
    have HQ : (100:ℝ) ≤ Q := by exact_mod_cast hQ100
    have H := mul_le_mul HQ (show (6:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
      (by norm_num) hQreal.le
    exact Int.lt_floor_iff.mpr (by norm_num; linarith)
  have hB' : 10*C.boundU ≤ 9*Q := by
    have H := Int.floor_le ((Q:ℝ)*(9/10))
    change (C.boundU:ℝ) ≤ _ at H
    have W : 10*(C.boundU:ℝ) ≤ 9*(Q:ℝ) := by linarith
    exact_mod_cast W
  have hU : |u| ≤ C.boundU := abs_le.mpr (clip_bounds _ _ _ (by omega))
  have hU2 : 100*(u*u) ≤ 81*(Q*Q) := by
    have H : 10*|u| ≤ 9*Q := by omega
    have H' := mul_le_mul H H (show 0 ≤ 10*|u| by positivity) (show 0 ≤ 9*Q by positivity)
    have E : |u| * |u| = u*u := by
      rw [← abs_mul,abs_of_nonneg (mul_self_nonneg _)]
    nlinarith only [H',E,show (10*|u|)*(10*|u|)=100*(|u| * |u|) by ring]
  have hFloor : square p u*Q ≤ u*u := Int.ediv_mul_le _ hQ.ne'
  have rG : s*s ≤ rad*Q := by
    change s*s ≤ (Q-square p u)*Q
    have E : Q*Q = 16*(s*s) := by rw [hQs]; ring
    nlinarith only [hFloor,hU2,E]
  have hRad : 0 ≤ rad := by
    by_contra H
    exact (not_lt_of_ge ((mul_self_nonneg s).trans rG)) (mul_neg_of_neg_of_pos (lt_of_not_ge H) hQ)
  have gg : s ≤ g := floor_sqrt_at_least p hRad (by omega) rG
  have hHalf : Q/2 = 2*s := by omega
  have hLam : 2*s ≤ lam := by
    change 2*s ≤ (2*(k:ℤ)+1)*(Q/2)
    rw [hHalf]
    have H : 1 ≤ 2*(k:ℤ)+1 := by omega
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H (show 0 ≤ 2*s by omega)
  have dd : 2*s ≤ d :=
    floor_sqrt_at_least p (by omega : 0 ≤ lam) (by omega : 0 ≤ 2*s) (by
      change (2*s)*(2*s) ≤ lam*Q
      have H := mul_le_mul_of_nonneg_right hLam hQ.le
      rw [hQs] at H
      nlinarith [mul_self_nonneg s])
  have hw : 1 ≤ w := by
    apply Int.le_ediv_of_mul_le hQ
    rw [one_mul,hQs]
    have H := mul_le_mul dd gg (show 0 ≤ s by omega) (show 0 ≤ d by omega)
    have J := mul_le_mul_of_nonneg_left (show 2 ≤ s by omega) (show 0 ≤ 2*s by omega)
    nlinarith
  exact ⟨hB,hP,hRad,by omega,lt_of_lt_of_le (by decide)
    (floor_sqrt_at_least p (by omega : 0 ≤ w) (by decide : (0:ℤ) ≤ 1) (by
      have H := mul_le_mul hw (show 1 ≤ Q by omega) (by decide : (0:ℤ) ≤ 1) (by omega : 0 ≤ w)
      simpa only [mul_one] using H))⟩

end HermiteIntegerEvaluator


set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

theorem Operation.fits_of_inputs (op : Operation) (u : ℕ → ℤ) (m H : ℕ)
    (hH : H*H+2*H+1 < 2^m) (hDom : op.domain u)
    (hSize : ∀ a ∈ op.inputs u, a.natAbs ≤ H) : op.fits m u := by
  cases op with
  | constant a =>
    exact (hSize a (by simp [Operation.inputs])).trans_lt (by omega)
  | neg a => trivial
  | add a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    change (u a).natAbs+(u b).natAbs < 2^m
    omega
  | mul a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    exact (Nat.mul_le_mul ha hb).trans_lt (by omega)
  | div a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    exact ⟨hDom,by omega,by omega⟩
  | sqrt a => exact hDom
  | select a b c => trivial

theorem safe_of_prefix_inputs (m H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : H*H+2*H+1 < 2^m)
    (hTrace : ∀ i : Fin code.length,
      let regs := run u (code.take i.val)
      (code.get i).op.domain regs ∧ ∀ a ∈ (code.get i).op.inputs regs, a.natAbs ≤ H) :
    safe m u code := by
  induction code generalizing u with
  | nil => trivial
  | cons op code ih =>
    refine ⟨?_,ih (op.step u) ?_⟩
    · have h := hTrace ⟨0,by simp⟩
      exact op.op.fits_of_inputs u m H hH h.1 h.2
    · intro i
      exact hTrace ⟨i.val+1,by simpa using Nat.succ_lt_succ i.isLt⟩

theorem power_word_margin (p : ℕ) : (2^p:ℕ)*(2^p)+2*2^p+1 < 2^((p+2)*2) := by
  have H : 1 ≤ (2^p:ℕ) := one_le_pow₀ (by decide)
  have G : 1 ≤ (2^p:ℕ)*(2^p:ℕ) := Nat.mul_pos H H
  rw [pow_mul,pow_add]
  norm_num
  nlinarith [Nat.mul_le_mul_left (2^p:ℕ) H]

end Section5Verified.HermiteArithmetic


open Section5Verified.HermiteArithmetic
set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := List.foldl_append

theorem safe_append (m : ℕ) (u : ℕ → ℤ) (a b : List Instruction)
    (ha : safe m u a) (hb : safe m (run u a) b) : safe m u (a++b) := by
  induction a generalizing u with
  | nil => exact hb
  | cons i is ih => exact ⟨ha.1,ih (i.step u) ha.2 hb⟩

/-- An arithmetic fragment returns a register, preserves earlier registers and
extends a safe integer trace with its specified result. -/
def Satisfies {m : ℕ} (e : Emitter m ℕ)
    (P : ℕ → (ℕ → ℤ) → Prop) (F : (ℕ → ℤ) → ℤ) : Prop :=
  ∀ s initial, let before := run initial s.code
    P s.next before → safe m initial s.code →
    let result := e s
    let after := run initial result.2.code
    s.next ≤ result.2.next ∧ result.1 < result.2.next ∧
      safe m initial result.2.code ∧ after result.1 = F before ∧
      ∀ j < s.next, after j = before j

theorem Satisfies.emit {m : ℕ} (op : Operation) :
    Satisfies (emit (m := m) op) (fun _ u => op.fits m u) (fun u => op.eval u) := by
  intro s initial before hp hs result after
  have E : after = Instruction.step before ⟨op,s.next⟩ := by
    change run initial (s.code ++ [⟨op,s.next⟩]) = _
    rw [run_append]
    rfl
  change s.next ≤ s.next+1 ∧ s.next < s.next+1 ∧
    safe m initial (s.code++[⟨op,s.next⟩]) ∧ after s.next = _ ∧ _
  rw [E]
  refine ⟨by omega,by omega,safe_append m initial s.code [⟨op,s.next⟩] hs ⟨hp,trivial⟩,?_,?_⟩
  · exact Function.update_self ..
  · intro j hj
    exact Function.update_of_ne (Nat.ne_of_lt hj) _ _

theorem Satisfies.weaken {m : ℕ} {e : Emitter m ℕ}
    {P Q : ℕ → (ℕ → ℤ) → Prop} {F : (ℕ → ℤ) → ℤ}
    (h : Satisfies e P F) (hp : ∀ n u, Q n u → P n u) : Satisfies e Q F :=
  fun s initial H hsafe => h s initial (hp _ _ H) hsafe

/-- Composition allows the second stage to use the result of the first along
with any previously live registers. -/
theorem Satisfies.bind {m : ℕ} {e : Emitter m ℕ} {f : ℕ → Emitter m ℕ}
    {P Q : ℕ → (ℕ → ℤ) → Prop} {R : ℕ → ℕ → (ℕ → ℤ) → Prop}
    {F : (ℕ → ℤ) → ℤ} {G : ℕ → (ℕ → ℤ) → ℤ} {H : (ℕ → ℤ) → ℤ}
    (he : Satisfies e P F) (hf : ∀ i, Satisfies (f i) (R i) (G i))
    (hP : ∀ n u, Q n u → P n u)
    (hG : ∀ n u v i n', Q n u → n ≤ n' → i < n' →
      v i = F u → (∀ j < n, v j = u j) → R i n' v ∧ G i v = H u) :
    Satisfies (e >>= f) Q H := by
  intro s initial before hQ hs
  let V := e s
  let mid := run initial V.2.code
  have E := he s initial (hP s.next before hQ) hs
  have J := hG s.next before mid V.1 V.2.next hQ E.1 E.2.1 E.2.2.2.1 E.2.2.2.2
  have I := hf V.1 V.2 initial J.1 E.2.2.1
  let W := f V.1 V.2
  change s.next ≤ W.2.next ∧ W.1 < W.2.next ∧ safe m initial W.2.code ∧ _ ∧ _
  exact ⟨E.1.trans I.1,I.2.1,I.2.2.1,I.2.2.2.1.trans J.2,
    fun j hj => (I.2.2.2.2 j (hj.trans_le E.1)).trans (E.2.2.2.2 j hj)⟩

theorem Satisfies.product {m : ℕ} (scale a b : ℕ) :
    Satisfies (product (m := m) scale a b)
      (fun n u => scale < n ∧ 0 < u scale ∧ 2*(u scale).natAbs ≤ 2^m ∧
        (u a).natAbs*(u b).natAbs+1 < 2^m)
      (fun u => (u a*u b)/u scale) := by
  refine Satisfies.bind (Satisfies.emit (.mul a b)) (fun i => Satisfies.emit (.div i scale)) ?_ ?_
  · intro n u h
    change (u a).natAbs*(u b).natAbs < 2^m
    omega
  · intro n u v i n' h hn hi hOut hKeep
    have H := hKeep scale h.1
    change (0 < v scale ∧ 2*(v scale).natAbs ≤ 2^m ∧ (v i).natAbs+1 < 2^m) ∧
      v i/v scale = (u a*u b)/u scale
    rw [H]
    change v i = u a*u b at hOut
    rw [hOut,Int.natAbs_mul]
    exact ⟨⟨h.2.1,h.2.2.1,h.2.2.2⟩,rfl⟩

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

abbrev LiveValues := ℕ → ℤ

/-- A fragment can return a tuple or a list of register addresses. Its postcondition
identifies the live registers and integer values available to the following fragment. -/
def Verifies {m : ℕ} {α : Type} (e : Emitter m α)
    (Q : ℕ → LiveValues → Prop)
    (R : ℕ → LiveValues → α → ℕ → LiveValues → Prop) : Prop :=
  ∀ s initial, let before := run initial s.code
    Q s.next before → safe m initial s.code →
    let T := e s
    let after := run initial T.2.code
    s.next ≤ T.2.next ∧ safe m initial T.2.code ∧ R s.next before T.1 T.2.next after ∧
      ∀ i < s.next, after i = before i

theorem Verifies.of_satisfies {m : ℕ} {e : Emitter m ℕ}
    {Q : ℕ → LiveValues → Prop} {F : LiveValues → ℤ} (h : Satisfies e Q F) :
    Verifies e Q (fun _ before addr n after => addr < n ∧ after addr = F before) := by
  intro s initial before hQ hs
  have H := h s initial hQ hs
  exact ⟨H.1,H.2.2.1,⟨H.2.1,H.2.2.2.1⟩,H.2.2.2.2⟩

theorem Verifies.satisfies {m : ℕ} {e : Emitter m ℕ}
    {Q : ℕ → LiveValues → Prop} {F : LiveValues → ℤ}
    (h : Verifies e Q (fun _ before addr n after => addr < n ∧ after addr = F before)) :
    Satisfies e Q F := by
  intro s initial before hQ hs
  have H := h s initial hQ hs
  exact ⟨H.1,H.2.2.1.1,H.2.1,H.2.2.1.2,H.2.2.2⟩

theorem Verifies.pure {m : ℕ} {α : Type} (a : α) (Q : ℕ → LiveValues → Prop) :
    Verifies (pure a : Emitter m α) Q (fun _ _ x _ _ => x = a) :=
  fun _ _ _ hs => ⟨le_rfl,hs,rfl,fun _ _ => rfl⟩

theorem Verifies.consequence {m : ℕ} {α : Type} {e : Emitter m α}
    {P Q : ℕ → LiveValues → Prop}
    {R S : ℕ → LiveValues → α → ℕ → LiveValues → Prop}
    (h : Verifies e P R) (hP : ∀ n u, Q n u → P n u)
    (hR : ∀ n u a n' v, Q n u → R n u a n' v → S n u a n' v) :
    Verifies e Q S := by
  intro s initial before hQ hs
  have H := h s initial (hP _ _ hQ) hs
  exact ⟨H.1,H.2.1,hR _ _ _ _ _ hQ H.2.2.1,H.2.2.2⟩

theorem Verifies.bind {m : ℕ} {α β : Type} {a : Emitter m α} {b : α → Emitter m β}
    {Qa Q : ℕ → LiveValues → Prop} {Qb : α → ℕ → LiveValues → Prop}
    {Ra : ℕ → LiveValues → α → ℕ → LiveValues → Prop}
    {Rb : α → ℕ → LiveValues → β → ℕ → LiveValues → Prop}
    {R : ℕ → LiveValues → β → ℕ → LiveValues → Prop}
    (ha : Verifies a Qa Ra) (hb : ∀ x, Verifies (b x) (Qb x) (Rb x))
    (hQ : ∀ n u, Q n u → Qa n u)
    (hMid : ∀ n u x n' v, Q n u → n ≤ n' → Ra n u x n' v →
      (∀ j < n, v j = u j) → Qb x n' v)
    (hOut : ∀ n u x n' v y n'' w, Q n u → n ≤ n' → n' ≤ n'' →
      Ra n u x n' v → Rb x n' v y n'' w →
      (∀ j < n, v j = u j) → (∀ j < n', w j = v j) → R n u y n'' w) :
    Verifies (a >>= b) Q R := by
  intro s initial before hs hsafe
  let Ta := a s
  let mid := run initial Ta.2.code
  let Tb := b Ta.1 Ta.2
  let after := run initial Tb.2.code
  have H := ha s initial (hQ _ _ hs) hsafe
  have J := hb Ta.1 Ta.2 initial
    (hMid s.next before Ta.1 Ta.2.next mid hs H.1 H.2.2.1 H.2.2.2) H.2.1
  change s.next ≤ Tb.2.next ∧ safe m initial Tb.2.code ∧
    R s.next before Tb.1 Tb.2.next after ∧ _
  refine ⟨H.1.trans J.1,J.2.1,?_,?_⟩
  · exact hOut s.next before Ta.1 Ta.2.next mid Tb.1 Tb.2.next after hs
      H.1 J.1 H.2.2.1 J.2.2.1 H.2.2.2 J.2.2.2
  · intro j hj
    exact (J.2.2.2 j (hj.trans_le H.1)).trans (H.2.2.2 j hj)

end HermiteArithmeticTrace


open HermiteIntegerEvaluator Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem satisfies_sub {m : ℕ} (a b : ℕ) :
    Satisfies (sub (m := m) a b)
      (fun n u => a < n ∧ (u a).natAbs+(u b).natAbs < 2^m) (fun u => u a-u b) := by
  refine Satisfies.bind (Satisfies.emit (.neg b)) (fun i => Satisfies.emit (.add a i)) ?_ ?_
  · intro n u h; trivial
  · intro n u v i n' h hn hi hOut hKeep
    change v i = -u b at hOut
    change ((v a).natAbs+(v i).natAbs < 2^m) ∧ v a+v i = _
    rw [hOut,hKeep a h.1,Int.natAbs_neg,← sub_eq_add_neg]
    exact ⟨h.2,rfl⟩

private def selectThreshold {m : ℕ} (tag current : ℕ) (limit value : ℤ) : Emitter m ℕ :=
  (constant limit >>= sub tag) >>= fun pred => constant value >>= chooseBySign pred current

private theorem satisfies_choose_const {m : ℕ} (pred current : ℕ) (value : ℤ) :
    Satisfies (do chooseBySign (m := m) pred current (← constant value))
      (fun n u => pred < n ∧ current < n ∧ value.natAbs < 2^m)
      (fun u => if u pred < 0 then u current else value) := by
  refine Satisfies.bind (Satisfies.emit (.constant value))
    (fun c => Satisfies.emit (.select pred current c)) ?_ ?_
  · intro n u h
    exact h.2.2
  · intro n u v i n' h hn hi hOut hKeep
    change v i = value at hOut
    change True ∧ (if v pred < 0 then v current else v i) = _
    rw [hOut,hKeep pred h.1,hKeep current h.2.1]
    exact ⟨trivial,rfl⟩

theorem satisfies_sub_const {m : ℕ} (tag : ℕ) (limit : ℤ) :
    Satisfies (do sub (m := m) tag (← constant limit))
      (fun n u => tag < n ∧ (u tag).natAbs+limit.natAbs < 2^m)
      (fun u => u tag-limit) := by
  refine Satisfies.bind (Satisfies.emit (.constant limit)) (satisfies_sub tag) ?_ ?_
  · intro n u h
    change limit.natAbs < 2^m
    omega
  · intro n u v i n' h hn hi hOut hKeep
    change v i = limit at hOut
    rw [hOut,hKeep tag h.1]
    exact ⟨⟨h.1.trans_le hn,h.2⟩,rfl⟩

theorem satisfies_selectThreshold {m : ℕ} (tag current : ℕ) (limit value : ℤ) :
    Satisfies (selectThreshold (m := m) tag current limit value)
      (fun n u => tag < n ∧ current < n ∧
        (u tag).natAbs + limit.natAbs < 2^m ∧ value.natAbs < 2^m)
      (fun u => if u tag < limit then u current else value) := by
  unfold selectThreshold
  refine Satisfies.bind (satisfies_sub_const tag limit)
    (fun j => satisfies_choose_const j current value) ?_ ?_
  · intro n u h
    exact ⟨h.1,h.2.2.1⟩
  · intro n u v j n' h hn hj hOut hKeep
    change (j < n' ∧ current < n' ∧ value.natAbs < 2^m) ∧
      (if v j < 0 then v current else value) = _
    refine ⟨⟨hj,h.2.1.trans_le hn,h.2.2.2⟩,?_⟩
    simp only [hOut,hKeep current h.2.1,sub_neg]

def pick (inputs : List (ℤ × ℤ)) (tag current : ℤ) : ℤ :=
  inputs.foldl (fun c kv => if tag < kv.1 then c else kv.2) current

def emitLookup {m : ℕ} (tag current : ℕ) : List (ℤ × ℤ) → Emitter m ℕ
  | [] => pure current
  | (limit,value)::rest => do
    let j ← selectThreshold tag current limit value
    emitLookup tag j rest

theorem satisfies_lookup {m : ℕ} (tag current : ℕ) (xs : List (ℤ × ℤ)) :
    Satisfies (emitLookup (m := m) tag current xs)
      (fun n u => tag < n ∧ current < n ∧
        ∀ kv ∈ xs, (u tag).natAbs+kv.1.natAbs < 2^m ∧ kv.2.natAbs < 2^m)
      (fun u => pick xs (u tag) (u current)) := by
  induction xs generalizing current with
  | nil =>
    intro s u before h hs
    exact ⟨le_rfl,h.2.1,hs,rfl,fun _ _ => rfl⟩
  | cons kv tail ih =>
    obtain ⟨limit,value⟩ := kv
    change Satisfies (selectThreshold tag current limit value >>= fun j => emitLookup tag j tail) _ _
    refine Satisfies.bind (satisfies_selectThreshold tag current limit value) ih ?_ ?_
    · intro n u h
      exact ⟨h.1,h.2.1,(h.2.2 (limit,value) (by simp)).1,(h.2.2 (limit,value) (by simp)).2⟩
    · intro n u v j n' h hn hj hOut hKeep
      have E := hKeep tag h.1
      refine ⟨⟨h.1.trans_le hn,hj,?_⟩,?_⟩
      · intro kv hk
        rw [E]
        exact h.2.2 kv (List.mem_cons_of_mem _ hk)
      · rw [E,hOut]
        rfl

theorem pick_append (xs ys : List (ℤ × ℤ)) (tag current : ℤ) :
    pick (xs++ys) tag current = pick ys tag (pick xs tag current) := List.foldl_append

theorem pick_below (xs : List (ℤ × ℤ)) (tag current : ℤ)
    (h : ∀ kv ∈ xs, tag < kv.1) : pick xs tag current = current := by
  induction xs generalizing current with
  | nil => rfl
  | cons i is ih =>
    change pick is tag (if tag < i.1 then current else i.2) = current
    rw [if_pos (h i (by simp))]
    exact ih current (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem pick_at_boundary (xs ys : List (ℤ × ℤ)) (tag current limit value : ℤ)
    (h : limit ≤ tag) (H : ∀ kv ∈ ys, tag < kv.1) :
    pick (xs ++ (limit,value)::ys) tag current = value := by
  rw [pick_append]
  change pick ys tag (if tag < limit then pick xs tag current else value) = value
  rw [if_neg (not_lt.mpr h)]
  exact pick_below ys tag value H

theorem pick_range_last (n j : ℕ) (tag base : ℤ)
    (limit value : ℕ → ℤ) (hj : j < n) (h : limit j ≤ tag)
    (hi : ∀ i, j < i → i < n → tag < limit i) :
    pick ((List.range n).map fun i => (limit i,value i)) tag base = value j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,pick_append]
    change (if tag < limit n then pick ((List.range n).map fun i => (limit i,value i)) tag base
      else value n) = value j
    by_cases E : n = j
    · subst n
      simp only [if_neg (not_lt.mpr h)]
    · have hJ : j < n := by omega
      rw [if_pos (hi n hJ (by omega))]
      exact ih hJ (fun i hI hi' => hi i hI (by omega))

theorem selectScale_eq_lookup {m : ℕ} (C : Constants) (q k current : ℕ) (xs : List ℕ) :
    selectScale (m := m) C q k current xs =
      emitLookup k current (xs.map fun w => (widthThreshold q w,C.packetScale w)) := by
  induction xs generalizing current with
  | nil => rfl
  | cons w ws ih =>
    simp only [selectScale,List.map_cons,emitLookup,selectThreshold,bind_assoc]
    simp only [ih]

theorem selectLowCoefficient_eq_lookup {m : ℕ} (C : Constants) (k i current : ℕ) (xs : List ℕ) :
    selectLowCoefficient (m := m) C k i current xs =
      emitLookup k current (xs.map fun j : ℕ => ((j:ℤ),(C.lowCoefficients j).getD i 0)) := by
  induction xs generalizing current with
  | nil => rfl
  | cons w ws ih =>
    simp only [selectLowCoefficient,List.map_cons,emitLookup,selectThreshold,bind_assoc]
    simp only [ih]

theorem pickScale_eq (C : Constants) (q k : ℕ) (base : ℤ)
    (hw : (q+(k+1).log2)/2+2 ≤ q) :
    pick ((List.range (q+1)).map fun w => (widthThreshold q w,C.packetScale w)) k base =
      C.packetScale ((q+(k+1).log2)/2+2) := by
  have H := widthThreshold_correct q ((q+(k+1).log2)/2+2) k
  apply pick_range_last _ _ _ _ _ _ (by omega) (H.mpr le_rfl)
  intro i hi _
  exact lt_of_not_ge (fun h => (not_lt.mpr ((widthThreshold_correct q i k).mp h)) hi)

theorem pickLowCoefficient_eq (C : Constants) (K k i : ℕ) (base : ℤ) (h : k < K) :
    pick ((List.range K).map fun j : ℕ => ((j:ℤ),(C.lowCoefficients j).getD i 0)) k base =
      (C.lowCoefficients k).getD i 0 := by
  apply pick_range_last _ k _ _ _ _ h (by exact_mod_cast le_rfl (a := k))
  intro j hj _
  exact_mod_cast hj

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem satisfies_min {m : ℕ} (a b : ℕ) :
    Satisfies (min (m := m) a b)
      (fun n u => a < n ∧ b < n ∧ (u a).natAbs+(u b).natAbs < 2^m)
      (fun u => Min.min (u a) (u b)) := by
  refine Satisfies.bind (satisfies_sub a b) (fun d => Satisfies.emit (.select d a b)) ?_ ?_
  · intro n u h
    exact ⟨h.1,h.2.2⟩
  · intro n u v d n' h hn hd hOut hKeep
    change True ∧ (if v d < 0 then v a else v b) = _
    rw [hOut,hKeep a h.1,hKeep b h.2.1]
    constructor
    · trivial
    · by_cases H : u a < u b
      · simp only [sub_neg.mpr H,if_true,min_eq_left H.le]
      · simp only [show ¬u a-u b<0 from fun q => H (sub_neg.mp q),if_false,min_eq_right (not_lt.mp H)]

theorem satisfies_max {m : ℕ} (a b : ℕ) :
    Satisfies (max (m := m) a b)
      (fun n u => a < n ∧ b < n ∧ (u a).natAbs+(u b).natAbs < 2^m)
      (fun u => Max.max (u a) (u b)) := by
  refine Satisfies.bind (satisfies_sub a b) (fun d => Satisfies.emit (.select d b a)) ?_ ?_
  · intro n u h
    exact ⟨h.1,h.2.2⟩
  · intro n u v d n' h hn hd hOut hKeep
    change True ∧ (if v d < 0 then v b else v a) = _
    rw [hOut,hKeep a h.1,hKeep b h.2.1]
    constructor
    · trivial
    · by_cases H : u a < u b
      · simp only [sub_neg.mpr H,if_true,max_eq_right H.le]
      · simp only [show ¬u a-u b<0 from fun q => H (sub_neg.mp q),if_false,max_eq_left (not_lt.mp H)]

theorem satisfies_clip {m : ℕ} (a b x H : ℕ) (hH : H+H < 2^m) :
    Satisfies (clip (m := m) a b x)
      (fun n u => a < n ∧ b < n ∧ x < n ∧ (u a).natAbs ≤ H ∧ (u b).natAbs ≤ H ∧ (u x).natAbs ≤ H)
      (fun u => Max.max (u a) (Min.min (u b) (u x))) := by
  refine Satisfies.bind (satisfies_min b x) (satisfies_max a) ?_ ?_
  · intro n u h
    exact ⟨h.2.1,h.2.2.1,(Nat.add_le_add h.2.2.2.2.1 h.2.2.2.2.2).trans_lt hH⟩
  · intro n u v d n' h hn hd hOut hKeep
    rw [hOut,hKeep a h.1]
    refine ⟨⟨h.1.trans_le hn,hd,?_⟩,rfl⟩
    refine (Nat.add_le_add h.2.2.2.1 ?_).trans_lt hH
    rcases min_choice (u b) (u x) with E|E
    · rw [E]
      exact h.2.2.2.2.1
    · rw [E]
      exact h.2.2.2.2.2

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace HermiteArithmeticTrace

theorem min_by_difference (x y : ℤ) :
    (if x + -y < 0 then x else y) = Min.min x y := by
  rw [← sub_eq_add_neg]
  by_cases h : x < y
  · simp only [sub_neg.mpr h,if_true,min_eq_left h.le]
  · simp only [show ¬x-y<0 from fun H => h (sub_neg.mp H),if_false,min_eq_right (not_lt.mp h)]

theorem max_by_difference (x y : ℤ) :
    (if x + -y < 0 then y else x) = Max.max x y := by
  rw [← sub_eq_add_neg]
  by_cases h : x < y
  · simp only [sub_neg.mpr h,if_true,max_eq_right h.le]
  · simp only [show ¬x-y<0 from fun H => h (sub_neg.mp H),if_false,max_eq_left (not_lt.mp h)]

theorem portable_sqrt_matches (p : ℕ) (l : ℤ) (hl : 0 ≤ l) :
    (Nat.sqrt (l*scale p).natAbs:ℤ) = squareRoot p l := by
  have E (w : ℤ) (hw : 0 ≤ w) : w.toNat = w.natAbs := by
    have H := Int.toNat_add_toNat_neg_eq_natAbs w
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr hw), Nat.add_zero] at H
    exact H
  rw [squareRoot,Int.natAbs_mul,E l hl,E (scale p) (scale_pos p).le]

theorem coordinates_raw_run (r p start : ℕ) (hr : 3 ≤ r) (C : Constants) (i : Inputs) (u : LiveValues)
    (hOffset : i.offset < start) (hDegree : i.twiceLambda < start)
    (hDegree₀ : 0 ≤ u i.twiceLambda) (hGrid : 0 ≤ C.boundU)
    (hp : 1 ≤ p) :
    let T := profileCoordinates hr p C i ⟨start,[]⟩
    let v := run u T.2.code
    let (Q, z, two, four, l, d, x, x₂) := T.1
    let lam := u i.twiceLambda * (scale p/2)
    let coord := HermiteIntegerEvaluator.clip (-C.boundU) C.boundU
      (ratio p (u i.offset*C.gridStep) (2*squareRoot p lam))
    v Q = scale p ∧ v z = 0 ∧ v two = 2 ∧ v four = 4 ∧ v l = lam ∧
      v d = squareRoot p lam ∧ v x = coord ∧ v x₂ = square p coord := by
  intro T v
  dsimp only [T,v,profileCoordinates,constant,add,div,prod,root,neg,quotient,product,sub,clip,min,max,chooseBySign,emit,
    Bind.bind,Pure.pure,StateT.bind,StateT.pure,run,Instruction.step,Operation.eval]
  simp (config := {maxSteps := 1000000}) (disch := omega) only [List.nil_append,List.append_assoc,List.cons_append,List.foldl_cons,List.foldl_nil,
    Instruction.step,Operation.eval,Function.update_self,Function.update_of_ne,Int.reduceNeg,Int.neg_neg,sub_eq_add_neg,sub_neg]
  have hl : 0 ≤ u i.twiceLambda*(scale p/2) :=
    mul_nonneg hDegree₀ (Int.ediv_nonneg (scale_pos p).le (by norm_num))
  simp only [portable_sqrt_matches p _ hl,min_by_difference,max_by_difference, HermiteIntegerEvaluator.clip,
    ratio,square,multiply,and_self]

end HermiteArithmeticTrace


set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

def Operation.literalFits (H : ℕ) : Operation → Prop
  | .constant a => a.natAbs ≤ H
  | _ => True

theorem Operation.inputs_fit {H : ℕ} {u : ℕ → ℤ} (op : Operation)
    (h : ∀ i, (u i).natAbs ≤ H) (hConst : op.literalFits H) :
    ∀ a ∈ op.inputs u, a.natAbs ≤ H := by
  cases op <;> simp only [Operation.inputs,List.mem_cons,List.mem_nil_iff,or_false] <;> aesop

theorem Operation.literal_fits_mono (op : Operation) {a b : ℕ} (h : a ≤ b)
    (H : op.literalFits a) : op.literalFits b := by
  cases op <;> simp only [Operation.literalFits] at * <;> first | trivial | exact H.trans h

theorem Operation.result_bound {H : ℕ} {u : ℕ → ℤ} (op : Operation)
    (hH : 2 ≤ H) (h : ∀ i, (u i).natAbs ≤ H) (hConst : op.literalFits H) :
    (op.eval u).natAbs ≤ H^2 := by
  have H₂ : H ≤ H^2 := by
    rw [pow_two]
    have J := Nat.mul_le_mul_right H (show 1 ≤ H by omega)
    simpa only [one_mul] using J
  cases op with
  | constant a => exact hConst.trans H₂
  | neg a =>
    change (-u a).natAbs ≤ H^2
    rw [Int.natAbs_neg]
    exact (h a).trans H₂
  | add a b =>
    change (u a+u b).natAbs ≤ H^2
    refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (h a) (h b)).trans ?_)
    rw [pow_two]
    have J := Nat.mul_le_mul_right H hH
    omega
  | mul a b =>
    change (u a*u b).natAbs ≤ H^2
    rw [Int.natAbs_mul,pow_two]
    exact Nat.mul_le_mul (h _) (h _)
  | div a b => exact (Int.natAbs_ediv_le_natAbs _ _).trans ((h a).trans H₂)
  | sqrt a =>
    change (Nat.sqrt (u a).natAbs:ℤ).natAbs ≤ H^2
    rw [Int.natAbs_natCast]
    exact (Nat.sqrt_le_self _).trans ((h a).trans H₂)
  | select a b c =>
    change (if u a < 0 then u b else u c).natAbs ≤ H^2
    split_ifs
    · exact (h b).trans H₂
    · exact (h c).trans H₂

theorem run_fixed_block_bound (H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : 2 ≤ H) (hu : ∀ j, (u j).natAbs ≤ H) (hc : ∀ i ∈ code, i.op.literalFits H) :
    ∀ j, (run u code j).natAbs ≤ H^(2^code.length) := by
  induction code generalizing H u with
  | nil => simpa [run] using hu
  | cons i is ih =>
    have HH : H ≤ H^2 := by
      rw [pow_two]
      simpa only [one_mul] using Nat.mul_le_mul_right H (show 1 ≤ H by omega)
    have hS (j : ℕ) : ((i.step u) j).natAbs ≤ H^2 := by
      unfold Instruction.step
      by_cases hj : j = i.dst
      · rw [hj,Function.update_self]
        exact i.op.result_bound hH hu (hc i (by simp))
      · rw [Function.update_of_ne hj]
        exact (hu j).trans HH
    have H' (j : Instruction) (hj : j ∈ is) : j.op.literalFits (H^2) := by
      exact j.op.literal_fits_mono HH (hc j (List.mem_cons_of_mem _ hj))
    intro j
    have J := ih _ _ (hH.trans HH) hS H' j
    rw [← pow_mul] at J
    change (run (i.step u) is j).natAbs ≤ H^2^(is.length+1)
    rw [pow_succ,mul_comm (2^is.length)]
    exact J

theorem safe_fixed_block (m H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : 2 ≤ H) (hu : ∀ j, (u j).natAbs ≤ H) (hc : ∀ i ∈ code, i.op.literalFits H)
    (hd : ∀ i : Fin code.length, (code.get i).op.domain (run u (code.take i.val)))
    (hWidth : let B := H^(2^code.length); B*B+2*B+1 < 2^m) :
    safe m u code := by
  let B := H^(2^code.length)
  apply safe_of_prefix_inputs m B u code hWidth
  intro i
  refine ⟨hd i,?_⟩
  apply Operation.inputs_fit
  · intro j
    have H := run_fixed_block_bound H u (code.take i.val) hH hu
      (fun a ha => hc a (List.mem_of_mem_take ha)) j
    refine H.trans ?_
    apply Nat.pow_le_pow_right (by omega)
    apply Nat.pow_le_pow_right (by decide)
    simp only [List.length_take]; exact min_le_right _ _
  · have Hin := hc (code.get i) (List.get_mem _ _)
    have HB : H ≤ B := by
      unfold B
      have HC : H^1 ≤ H^(2^code.length) :=
        Nat.pow_le_pow_right (by omega) (one_le_pow₀ (by decide))
      simpa only [pow_one] using HC
    exact (code.get i).op.literal_fits_mono HB Hin

end Section5Verified.HermiteArithmetic


set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

def domainSafe (u : ℕ → ℤ) : List Instruction → Prop
  | [] => True
  | i::is => i.op.domain u ∧ domainSafe (i.step u) is

theorem domainSafe_append (u : ℕ → ℤ) (xs ys : List Instruction) :
    domainSafe u (xs++ys) ↔ domainSafe u xs ∧ domainSafe (run u xs) ys := by
  induction xs generalizing u with
  | nil => simp [domainSafe,run]
  | cons i is ih =>
    change (i.op.domain u ∧ domainSafe (i.step u) (is++ys)) ↔
       ((i.op.domain u ∧ domainSafe (i.step u) is) ∧ domainSafe (run (i.step u) is) ys)
    rw [ih,and_assoc]

theorem domainSafe_prefix (u : ℕ → ℤ) (code : List Instruction) (h : domainSafe u code) :
    ∀ i : Fin code.length, (code.get i).op.domain (run u (code.take i.val)) := by
  induction code generalizing u with
  | nil => exact fun i => Fin.elim0 i
  | cons j js ih =>
    intro i
    refine Fin.cases h.1 (fun ii => ?_) i
    exact ih (j.step u) h.2 ii

theorem safe_fixed_block_of_domain (m H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : 2 ≤ H) (hu : ∀ j, (u j).natAbs ≤ H) (hc : ∀ i ∈ code, i.op.literalFits H)
    (hd : domainSafe u code)
    (hWidth : let B := H^(2^code.length); B*B+2*B+1 < 2^m) :
    safe m u code :=
  safe_fixed_block m H u code hH hu hc (domainSafe_prefix u code hd) hWidth

end Section5Verified.HermiteArithmetic


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace HermiteArithmeticTrace

private theorem step_at_Local_HermiteOscillatorPreludeRun (u : LiveValues) (op : Operation) (reg : ℕ) :
    (Instruction.mk op reg).step u reg = op.eval u := Function.update_self ..

private theorem step_other_Local_HermiteOscillatorPreludeRun (u : LiveValues) (op : Operation) (dst reg : ℕ) (h : reg ≠ dst) :
    (Instruction.mk op dst).step u reg = u reg := Function.update_of_ne h _ _


def phasePrelude {r : ℕ} (hr : 3 ≤ r) (sa u u₂ : ℕ) : Emitter (r*2) (ℕ × ℕ × ℕ) := do
  let a ← sub sa u₂
  let b ← prod a sa
  let g ← root hr b
  let c ← add sa g
  let t ← quotient sa u c
  let t₂ ← product sa t t
  pure (g,t,t₂)

def trigPrelude {m : ℕ} (sa two four θ : ℕ) (C : Constants) : Emitter m (ℕ × ℕ) := do
  let period ← constant C.period
  let twiceTheta ← prod two θ
  let numerator ← add twiceTheta period
  let denominator ← prod two period
  let periods ← div numerator denominator
  let displacement ← prod period periods
  let reduced ← sub θ displacement
  let v ← div reduced four
  let v₂ ← product sa v v
  pure (v,v₂)

theorem phase_prelude_run (r p start sa x x₂ : ℕ) (hr : 3 ≤ r) (u : LiveValues)
    (hs : sa < start) (hx : x < start) (hx₂ : x₂ < start)
    (hScale : u sa = scale p) (hSquare : u x₂ = square p (u x))
    (hRad : 0 ≤ scale p-square p (u x)) :
    let T := phasePrelude hr sa x x₂ ⟨start,[]⟩
    let v := run u T.2.code
    let (a,b,c) := T.1
    let g := squareRoot p (scale p-square p (u x))
    let t := ratio p (u x) (scale p+g)
    v a = g ∧ v b = t ∧ v c = square p t ∧ domainSafe u T.2.code := by
  intro T v
  dsimp only [T,v,phasePrelude,constant,add,div,prod,root,neg,quotient,product,sub,emit,
    Bind.bind,Pure.pure,StateT.bind,StateT.pure,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  have squareWord (z : ℤ) : z*z/scale p = square p z := rfl
  simp (config := {maxSteps := 1000000}) (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,
    step_at_Local_HermiteOscillatorPreludeRun,step_other_Local_HermiteOscillatorPreludeRun,Operation.eval,hScale,hSquare, ← sub_eq_add_neg,ratio,
    squareWord,portable_sqrt_matches p _ hRad]
  have hs₀ := scale_pos p
  have H := mul_nonneg hRad hs₀.le
  norm_num [H,hs₀,show 0 < scale p+squareRoot p (scale p-square p (u x)) by
    unfold squareRoot
    positivity]

theorem trig_prelude_run (m p start sa two four θ : ℕ) (u : LiveValues) (C : Constants)
    (hs : sa < start) (ht : two < start) (hf : four < start) (hθ : θ < start)
    (hScale : u sa = scale p) (hTwo : u two = 2) (hFour : u four = 4) (hP : 0 < C.period) :
    let T := trigPrelude (m := m) sa two four θ C ⟨start,[]⟩
    let a := phaseReduce (u θ) C.period/4
    run u T.2.code T.1.1 = a ∧ run u T.2.code T.1.2 = square p a ∧ domainSafe u T.2.code := by
  intro T a
  dsimp only [T,a,trigPrelude,constant,add,div,prod,neg,product,sub,emit,
    Bind.bind,Pure.pure,StateT.bind,StateT.pure,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  simp (config := {maxSteps := 1000000}) (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,
    step_at_Local_HermiteOscillatorPreludeRun,step_other_Local_HermiteOscillatorPreludeRun,Operation.eval,hScale,hTwo,hFour,
    phaseReduce,multiply,square]
  norm_num [hP,scale_pos p,show 0 < 2*C.period by positivity,sub_eq_add_neg]

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

private theorem step_at_Local_HermiteOscillatorPostludeRun (u : LiveValues) (op : Operation) (reg : ℕ) :
    (Instruction.mk op reg).step u reg = op.eval u := Function.update_self ..

private theorem step_other_Local_HermiteOscillatorPostludeRun (u : LiveValues) (op : Operation) (dst reg : ℕ) (h : reg ≠ dst) :
    (Instruction.mk op dst).step u reg = u reg := Function.update_of_ne h _ _

def phasePostlude {m : ℕ} (sa two u g lam t polynomial : ℕ) : Emitter m ℕ := do
  let arctan ← product sa t polynomial
  let ug ← product sa u g
  let twiceAtan ← prod two arctan
  let phase ← add ug twiceAtan
  product sa lam phase

def lowPrelude {m : ℕ} (sa zero lam u₂ flag : ℕ) (C : Constants) : Emitter m ℕ := do
  let lowLam ← chooseBySign flag lam zero
  let exponent ← product sa lowLam u₂
  let negExponent ← neg exponent
  let divisor ← constant C.lowExpScale
  div negExponent divisor

def highPostlude {r : ℕ} (hr : 3 ≤ r) (sa v cos sinePolynomial d g odd polarity : ℕ) :
    Emitter (r*2) ℕ := do
  let sin ← product sa v sinePolynomial
  let trig ← chooseBySign odd sin cos
  let negTrig ← neg trig
  let signed ← chooseBySign polarity negTrig trig
  let dg ← product sa d g
  let radicand ← prod dg sa
  let denom ← root hr radicand
  quotient sa signed denom

theorem phase_postlude_run {m p start sa two x g lam t polynomial : ℕ} (u : LiveValues)
    (hs : sa < start) (htwo : two < start) (hx : x < start) (hg : g < start)
    (hl : lam < start) (ht : t < start) (hpoly : polynomial < start)
    (hScale : u sa = scale p) (hTwo : u two = 2) :
    let T := phasePostlude (m := m) sa two x g lam t polynomial ⟨start,[]⟩
    run u T.2.code T.1 = multiply p (u lam)
      (multiply p (u x) (u g) + 2*multiply p (u t) (u polynomial)) ∧
        domainSafe u T.2.code := by
  intro T
  dsimp only [T,phasePostlude,add,div,prod,product,emit,Bind.bind,StateT.bind,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  simp (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,step_at_Local_HermiteOscillatorPostludeRun,step_other_Local_HermiteOscillatorPostludeRun,
    Operation.eval,hScale,hTwo,multiply,scale_pos,and_self]

theorem low_prelude_run {m p start sa zero lam x₂ flag : ℕ} (u : LiveValues) (C : Constants)
    (hs : sa < start) (hz : zero < start) (hl : lam < start) (hx : x₂ < start) (hf : flag < start)
    (hScale : u sa = scale p) (hZero : u zero = 0) (hDiv : 0 < C.lowExpScale) :
    let T := lowPrelude (m := m) sa zero lam x₂ flag C ⟨start,[]⟩
    run u T.2.code T.1 = -multiply p (if u flag < 0 then u lam else 0) (u x₂)/C.lowExpScale ∧
      domainSafe u T.2.code := by
  intro T
  have H : (0:ℤ) < C.lowExpScale := by exact_mod_cast hDiv
  dsimp only [T,lowPrelude,chooseBySign,constant,div,prod,neg,product,emit,
    Bind.bind,StateT.bind,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  simp (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,step_at_Local_HermiteOscillatorPostludeRun,step_other_Local_HermiteOscillatorPostludeRun,
    Operation.eval,hScale,hZero,multiply,scale_pos,and_self,H]

theorem high_postlude_run {r p start sa v cos sin d g odd polarity : ℕ} (hr : 3 ≤ r)
    (u : LiveValues)
    (hs : sa < start) (hv : v < start) (hc : cos < start) (hsi : sin < start)
    (hd : d < start) (hg : g < start) (ho : odd < start) (hp : polarity < start)
    (hScale : u sa = scale p)
    (hRad : 0 ≤ multiply p (u d) (u g))
    (hDen : 0 < squareRoot p (multiply p (u d) (u g))) :
    let T := highPostlude hr sa v cos sin d g odd polarity ⟨start,[]⟩
    let trig := if u odd < 0 then multiply p (u v) (u sin) else u cos
    let signed := if u polarity < 0 then -trig else trig
    run u T.2.code T.1 = ratio p signed (squareRoot p (multiply p (u d) (u g))) ∧
      domainSafe u T.2.code := by
  intro T trig signed
  have H : 0 ≤ multiply p (u d) (u g) * scale p := mul_nonneg hRad (scale_pos p).le
  have mulWord (a b : ℤ) : a*b/scale p = multiply p a b := rfl
  dsimp only [T,trig,signed,highPostlude,chooseBySign,add,div,prod,neg,product,quotient,root,emit,
    Bind.bind,StateT.bind,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  simp (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,step_at_Local_HermiteOscillatorPostludeRun,step_other_Local_HermiteOscillatorPostludeRun,
    Operation.eval,hScale,mulWord,portable_sqrt_matches p _ hRad,ratio,scale_pos,H,hDen,and_self,true_and,and_true]

end HermiteArithmeticTrace


open HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false

namespace HermiteArithmeticTrace

theorem profile_low_factored {m : ℕ} (sa zero lam u u₂ : ℕ) (C : Constants) (i : Inputs) :
    profileLow (m := m) sa zero lam u u₂ C i = (do
      let exponent ← lowPrelude sa zero lam u₂ i.isLow C
      let exp ← hornerConstants sa exponent C.expCoefficients
      let polynomial ← hornerFromWires sa u i.lowCoefficients
      product sa polynomial exp) := rfl

theorem profile_phase_factored {r : ℕ} (hr : 3 ≤ r) (sa two u u₂ lam : ℕ) (C : Constants) :
    profilePhase hr sa two u u₂ lam C = (do
      let (g,t,t₂) ← phasePrelude hr sa u u₂
      let poly ← hornerConstants sa t₂ C.arctanCoefficients
      let θ ← phasePostlude sa two u g lam t poly
      pure (g,θ)) := rfl

theorem profile_high_factored {r : ℕ} (hr : 3 ≤ r) (sa two four θ d g : ℕ)
    (C : Constants) (i : Inputs) :
    profileHigh hr sa two four θ d g C i = (do
      let (v,t) ← trigPrelude sa two four θ C
      let cos ← hornerConstants sa t C.cosCoefficients
      let sin ← hornerConstants sa t C.sinCoefficients
      highPostlude hr sa v cos sin d g i.isOdd i.isNegative) := rfl

theorem decoded_unit_implies_word_bound (p : ℕ) (x : ℤ)
    (hx : |decode p x| ≤ 1) : x.natAbs ≤ (scale p).natAbs := by
  have P : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have A : |(x:ℝ)| ≤ scale p := by
    unfold decode at hx
    rw [abs_div,abs_of_pos P] at hx
    simpa only [one_mul] using (div_le_iff₀ P).mp hx
  have h : |x| ≤ scale p := by exact_mod_cast A
  have H : ((x.natAbs:ℕ):ℤ) ≤ ((scale p).natAbs:ℤ) := by
    simpa only [Int.natCast_natAbs,abs_of_pos (scale_pos p)] using h
  exact_mod_cast H

end HermiteArithmeticTrace


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

set_option autoImplicit false
set_option linter.all false

namespace HermiteIntegerEvaluator

theorem normalized_low_exponent_word (p K k : ℕ) (u : ℤ)
    (hp : 1 ≤ p) (hε : (scale p:ℝ)⁻¹ ≤ 1/100) (hu : |decode p u| ≤ 9/10) :
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let e := -multiply p (if (k:ℤ)-K < 0 then lam else 0) (square p u)/((K+1:ℕ):ℤ)
    e.natAbs ≤ (scale p).natAbs := by
  intro lam e
  have E : (k:ℤ)-K < 0 ↔ k<K := by omega
  by_cases hk : k < K
  · have hNonneg : 0 ≤ lam := by
      unfold lam
      exact mul_nonneg (by positivity) (Int.ediv_nonneg (scale_pos p).le (by norm_num))
    have H := exact_degree_lambda p k hp
    change decode p lam = bulkLambda k at H
    have hh : decode p lam ≤ K := by
      rw [H]
      unfold bulkLambda
      have hk' : (k:ℝ)+1 ≤ K := by exact_mod_cast (show k+1 ≤ K by omega)
      linarith
    have J := (decoded_low_argument p K lam u (decode p u) hNonneg hh hu hu hε).1
    apply HermiteArithmeticTrace.decoded_unit_implies_word_bound
    simpa only [e,E,if_pos hk] using J
  · simp [e,E,hk,multiply]

theorem normalized_phase_argument_word (p : ℕ) (u : ℤ)
    (hε : (scale p:ℝ)⁻¹ ≤ 1/100) (hu : |decode p u| ≤ 9/10) :
    let g := squareRoot p (scale p-square p u)
    let t := ratio p u (scale p+g)
    (square p t).natAbs ≤ (scale p).natAbs := by
  intro g t
  have J := (decoded_half_angle_accuracy p u hu hε).1
  change |decode p t| ≤ 9/10 at J
  obtain ⟨hl,hh⟩ := decoded_square_bounds p t (J.trans (by norm_num))
  have H : ((square p t).natAbs:ℤ) ≤ ((scale p).natAbs:ℤ) := by
    simpa only [Int.natCast_natAbs,abs_of_nonneg hl,abs_of_pos (scale_pos p)] using hh
  exact_mod_cast H

theorem normalized_trig_argument_word (p q n K : ℕ) (γ : ℝ) (θ : ℤ)
    (hε : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let C := constants q p n K γ
    let x := phaseReduce θ C.period/4
    (square p x).natAbs ≤ (scale p).natAbs := by
  intro C x
  exact HermiteArithmeticTrace.decoded_unit_implies_word_bound _ _
    (phase_trig_word_range p q n K γ θ hε).2

end HermiteIntegerEvaluator

open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator

theorem solution :
  (∀ (K : ℕ) (γ : ℝ), 0 ≤ γ →
    ∃ M : ℕ, 100 ≤ M ∧ ∀ q p n : ℕ,
      let H := M*(2^p)*(2^q)*(n+1)
      ConstantEnvelope H K q (constants q p n K γ) ∧ (scale p).natAbs ≤ H ∧ n+1 ≤ H) ∧
  (∀ (q p k : ℕ) (z : Qubits q), 1 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let d := squareRoot p lam
    let xW := ((bitsValue z:ℤ)-(2^(q-1):ℕ))*encode p (gridSpacing (2^q))
    let uW := clip (-encode p (9/10)) (encode p (9/10)) (ratio p xW (2*d))
    |decode p uW| ≤ 9/10) ∧
  (∀ (p K k : ℕ) (u : ℤ), 1 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 → |decode p u| ≤ 9/10 →
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let e := -multiply p (if (k:ℤ)-K < 0 then lam else 0) (square p u)/((K+1:ℕ):ℤ)
    e.natAbs ≤ (scale p).natAbs) ∧
  (∀ (p : ℕ) (u : ℤ), (scale p:ℝ)⁻¹ ≤ 1/100 → |decode p u| ≤ 9/10 →
    let g := squareRoot p (scale p-square p u)
    let t := ratio p u (scale p+g)
    (square p t).natAbs ≤ (scale p).natAbs) ∧
  (∀ (p q n K : ℕ) (γ : ℝ) (θ : ℤ), (scale p:ℝ)⁻¹ ≤ 1/100 →
    let C := constants q p n K γ
    let x := phaseReduce θ C.period/4
    (square p x).natAbs ≤ (scale p).natAbs) := by
  refine ⟨uniform_constant_envelope, ?_, normalized_low_exponent_word,
    normalized_phase_argument_word, normalized_trig_argument_word⟩
  intro q p k z hp hε
  exact (decoded_clipped_tag q p k z hp hε).2.2.2.1
