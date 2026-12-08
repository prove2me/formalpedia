-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_fixed_point_low_branch_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T12:50:36.04658+00:00
-- url     : https://prove2.me/submissions/f7a5a642-e22d-4a06-872e-396fb7133a4b

import Mathlib
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
import Definitions.hex_8d.hex_21.Def_Section5Verified_HermiteTaylorCoefficients

set_option linter.all false


set_option autoImplicit false

theorem oscillator_high_coarse_budget (Z n ε τ ρ C μ d Δ theta thetaIdeal : ℝ)
    (hZ : 1 ≤ Z) (hn : 0 ≤ n) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (ht : 0 ≤ τ) (hρ : 0 ≤ ρ)
    (hC : 1 ≤ C) (hμ : 0 ≤ μ) (hμ' : μ ≤ Z) (hd : |d| ≤ 2*Z)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 12*Z*ε) (hIdeal : |thetaIdeal| ≤ 3*Z)
    (hθ : |theta-thetaIdeal| ≤ ε+μ*((15+2*(n*(n+2)+1))*ε+10*ρ+18*Δ)) :
    let U := Z^2*(n+1)^2*ε
    let V := 10*Z*ρ
    |theta| ≤ 3*Z+300*U+V ∧
    ε+3*(((n*(2+3*(n*C))+n*C+|theta|+2)*ε+2*C*τ)+
        (ε+μ*((15+2*(n*(n+2)+1))*ε+10*ρ+18*Δ)))+
      9*(4*ε+3*(|d| * (4*ε+5*Δ)+ε)) ≤ 6000*C*U+6*C*τ+6*V := by
  intro U V
  have HN : 1 ≤ (n+1)^2 := by nlinarith
  have HZ : 1 ≤ Z^2 := by nlinarith
  have UE : ε ≤ U := by
    unfold U
    calc
      _ = 1*1*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul HZ HN (by norm_num) (by positivity)) he
  have UZ : Z*ε ≤ U := by
    have H : Z ≤ Z^2 := by nlinarith
    unfold U
    calc
      _ = Z*1*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul H HN (by norm_num) (by positivity)) he
  have UZZ : Z^2*ε ≤ U := by
    unfold U
    have H := mul_le_mul_of_nonneg_left HN (sq_nonneg Z)
    nlinarith only [mul_le_mul_of_nonneg_right H he]
  have UN : Z*(n+1)^2*ε ≤ U := by
    have H : Z ≤ Z^2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (sq_nonneg _)) he
  have Hθ : ε+μ*((15+2*(n*(n+2)+1))*ε+10*ρ+18*Δ) ≤ 300*U+V := by
    have ha : 0 ≤ (15+2*(n*(n+2)+1))*ε+10*ρ+18*Δ := by positivity
    have hb := mul_le_mul_of_nonneg_right hμ' ha
    have hc := mul_le_mul_of_nonneg_left hΔ' (show 0 ≤ 18*Z by positivity)
    have ht : 15+2*(n*(n+2)+1) ≤ 17*(n+1)^2 := by nlinarith
    have ht' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht he) (show 0 ≤ Z by linarith)
    unfold V
    nlinarith only [hb,hc,ht',UE,UN,UZZ,he]
  have hAbs : |theta| ≤ 3*Z+300*U+V := by
    rw [show theta=(theta-thetaIdeal)+thetaIdeal by ring]
    exact (abs_add_le ..).trans (by linarith [hθ.trans Hθ])
  refine ⟨hAbs,?_⟩
  have hV : 0 ≤ V := by unfold V; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hC₀ : 0 ≤ C := by linarith
  have HθE := mul_le_mul_of_nonneg_right hAbs he
  have HUe := mul_le_mul_of_nonneg_left he₁ hU
  have HVe := mul_le_mul_of_nonneg_left he₁ hV
  have hdE := mul_le_mul hd (show 4*ε+5*Δ ≤ 4*ε+5*(12*Z*ε) by linarith)
    (by positivity) (show 0 ≤ 2*Z by positivity)
  have hnE : (n*(2+3*(n*C))+n*C)*ε ≤ 6*C*U := by
    have hPoly : n*(2+3*(n*C))+n*C ≤ 6*C*(n+1)^2 := by
      have hN := mul_le_mul_of_nonneg_left hC hn
      nlinarith [mul_nonneg hC₀ (sq_nonneg n)]
    have H := mul_le_mul_of_nonneg_right hPoly he
    have H' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left HZ (show 0 ≤ 6*C*(n+1)^2 by positivity)) he
    unfold U
    nlinarith only [H,H']
  have hCU := mul_le_mul_of_nonneg_right hC hU
  nlinarith only [hCU,UE,UZ,UZZ,Hθ,HθE,HUe,HVe,hdE,hnE]

theorem oscillator_low_coarse_budget (Z n ε τ C K k Δ : ℝ)
    (hZ : 1 ≤ Z) (hn : 0 ≤ n) (he : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hC : 1 ≤ C) (hK : 0 ≤ K) (hKC : K ≤ C) (hk : k+1 ≤ C) (hk₀ : 0 ≤ k)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 12*Z*ε) :
    let U := Z^2*(n+1)^2*ε
    let eP := (k+1)*(2*ε+C*Δ)
    let eV := (K+2)*ε+2*K*Δ
    let eE := n*(2*ε+n*C*eV)+2*C*τ
    eE ≤ 30*C^2*U+2*C*τ ∧ ε+2*eP+C*eE ≤ 60*C^3*U+2*C^2*τ := by
  intro U eP eV eE
  have HC : 0 ≤ C := by linarith
  have hZ₀ : 0 ≤ Z := by linarith
  have hU : 0 ≤ U := by unfold U; positivity
  have hN : 1 ≤ (n+1)^2 := by nlinarith
  have hZZ : Z ≤ Z^2 := by nlinarith
  have hZU : Z*ε ≤ U := by
    unfold U
    calc
      _ = Z*1*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hZZ hN zero_le_one (sq_nonneg _)) he
  have hE : ε ≤ Z*ε := by nlinarith only [mul_le_mul_of_nonneg_right hZ he]
  have hev : eV ≤ 27*C*Z*ε := by
    have H := mul_le_mul hKC hΔ' hΔ HC
    have J := mul_le_mul_of_nonneg_right hKC he
    have J' := mul_le_mul_of_nonneg_left hE HC
    have J'' := mul_le_mul_of_nonneg_right hC (show 0 ≤ Z*ε by positivity)
    dsimp [eV]
    nlinarith only [H,J,J',J'',hE]
  have hnU : n*ε ≤ U := by
    have H : n ≤ Z^2*(n+1)^2 := by
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Z^2 by nlinarith) (sq_nonneg (n+1))
      nlinarith
    unfold U
    exact mul_le_mul_of_nonneg_right H he
  have hNu : n*n*Z*ε ≤ U := by
    have H := mul_le_mul hZZ (show n*n ≤ (n+1)^2 by nlinarith)
      (mul_nonneg hn hn) (sq_nonneg _)
    unfold U
    nlinarith only [mul_le_mul_of_nonneg_right H he]
  have He := mul_le_mul_of_nonneg_left hev (show 0 ≤ n*n*C by positivity)
  have Hv := mul_le_mul_of_nonneg_left hNu (show 0 ≤ 27*C^2 by positivity)
  have hCC := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ C^2 by nlinarith) hU
  have hEE : eE ≤ 30*C^2*U+2*C*τ := by
    calc
      eE = 2*(n*ε)+(n*n*C)*eV+2*C*τ := by unfold eE; ring
      _ ≤ 2*U+27*C^2*U+2*C*τ := by
        have hPoly : (n*n*C)*eV ≤ 27*C^2*U :=
          (He.trans_eq (by ring)).trans Hv
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hnU (by norm_num)) hPoly) le_rfl
      _ ≤ _ := by linarith [hCC, mul_nonneg (sq_nonneg C) hU]
  refine ⟨hEE,?_⟩
  have HP : eP ≤ 14*C^2*U := by
    have H := mul_le_mul hk (add_le_add (show 2*ε ≤ 2*(Z*ε) by linarith)
      (mul_le_mul_of_nonneg_left hΔ' HC)) (by positivity) HC
    have J := mul_le_mul_of_nonneg_left hZU (show 0 ≤ 14*C^2 by positivity)
    have L := mul_le_mul_of_nonneg_right hC (show 0 ≤ C*Z*ε by positivity)
    dsimp [eP]
    nlinarith only [H,J,L]
  have h1 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ C^3 by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ C^2 by nlinarith) HC]) hU
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ C^2*U by positivity)
  have h3 := mul_le_mul_of_nonneg_left hEE HC
  have E : ε ≤ U := hE.trans hZU
  calc
    _ ≤ U+2*(14*C^2*U)+C*(30*C^2*U+2*C*τ) :=
      add_le_add (add_le_add E (mul_le_mul_of_nonneg_left HP (by norm_num))) h3
    _ = U+28*(C^2*U)+30*(C^3*U)+2*C^2*τ := by ring
    _ ≤ (C^3*U)+28*(C^3*U)+30*(C^3*U)+2*C^2*τ := by
      have hB : C^2*U ≤ C^3*U := calc
        _ ≤ C*(C^2*U) := by simpa only [one_mul] using h2
        _ = _ := by ring
      exact add_le_add (add_le_add (add_le_add (by simpa only [one_mul] using h1)
        (mul_le_mul_of_nonneg_left hB (by norm_num))) le_rfl) le_rfl
    _ ≤ _ := by linarith [mul_nonneg (show 0 ≤ C^3 by positivity) hU]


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


open Section5Verified.HermiteProposal Aux_w_53_hermite
open scoped BigOperators
set_option autoImplicit false

namespace HermiteIntegerEvaluator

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


open HermiteIntegerEvaluator
set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_mul_compound (p : ℕ) (a b : ℤ) (x y : ℝ)
    (A Y ea eb : ℝ) (ha : |decode p a| ≤ A) (hy : |y| ≤ Y)
    (he : |decode p a-x| ≤ ea) (hf : |decode p b-y| ≤ eb) :
    |decode p (multiply p a b)-x*y| ≤ (scale p:ℝ)⁻¹ + A*eb+Y*ea := by
  have H := decode_mul_error p a b
  have F := oscillator_mul_stability (decode p a) (decode p b) x y
  have eA := mul_le_mul ha hf (abs_nonneg _) ((abs_nonneg _).trans ha)
  have eB := mul_le_mul hy he (abs_nonneg _) ((abs_nonneg _).trans hy)
  rw [show decode p (multiply p a b)-x*y =
    (decode p (multiply p a b)-decode p a*decode p b) +
      (decode p a*decode p b-x*y) by ring]
  exact (abs_add_le ..).trans (by linarith)

theorem decoded_two_products (p : ℕ) (a b c : ℤ) (x y z : ℝ)
    (A B Y Z ea eb ec : ℝ)
    (ha : |decode p a| ≤ A) (hb : |decode p b| ≤ B) (hy : |y| ≤ Y) (hz : |z| ≤ Z)
    (hA : |decode p a-x| ≤ ea) (hB : |decode p b-y| ≤ eb) (hC : |decode p c-z| ≤ ec) :
    |decode p (multiply p a (multiply p b c))-x*(y*z)| ≤
      (scale p:ℝ)⁻¹+A*((scale p:ℝ)⁻¹+B*ec+Z*eb)+(Y*Z)*ea := by
  have H : |y*z| ≤ Y*Z := by
    rw [abs_mul]
    exact mul_le_mul hy hz (abs_nonneg _) ((abs_nonneg _).trans hy)
  apply decoded_mul_compound p a (multiply p b c) x (y*z) A (Y*Z) ea _ ha H hA
  exact decoded_mul_compound p b c y z B Z eb ec hb hz hB hC

end HermiteIntegerEvaluator


open Section5Verified.HermiteProposal

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_low_branch_error (q p L N K k : ℕ) (γ : ℝ) (lam u : ℤ)
    (U R : ℝ) (hLam : 0 ≤ lam) (hLam' : decode p lam = bulkLambda k) (hk : k < K)
    (hu : |decode p u| ≤ 9/10) (hU : |U| ≤ 9/10) (hL : (2:ℝ)*(K+1) ≤ L)
    (hp : (scale p:ℝ)⁻¹ ≤ 1/100)
    (hR : ((List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)).map abs).sum ≤ R) :
    let n := L+N
    let C := constants q p n K γ
    let ε := (scale p:ℝ)⁻¹
    let Δ := |decode p u-U|
    let v := -(multiply p lam (square p u))/((K+1:ℕ):ℤ)
    let e := horner p v C.expCoefficients
    let a := horner p u (C.lowCoefficients k)
    let eP := ((k:ℝ)+1)*(2*ε+R*Δ)
    let eV := ((K:ℝ)+2)*ε+2*K*Δ
    let eE := (n:ℝ)*(2*ε+n*Real.exp (K+1)*eV)+2*factorialCoeff (K+1) L*(1/2:ℝ)^N
    eE ≤ 1 →
    |decode p (multiply p a e) - section5_hermite_wave k (2*Real.sqrt (bulkLambda k)*U)| ≤
      ε+2*eP+R*eE := by
  intro n C ε Δ v e a eP eV eE hE
  let V := -(decode p lam*U^2)/(K+1)
  let P := ∑ j ∈ Finset.range (k+1), realLowCoefficient k j*U^j
  let E := Real.exp (-(bulkLambda k*U^2))
  have hK : decode p lam ≤ K := by
    rw [hLam']
    unfold bulkLambda
    have H : ((k:ℝ)+1) ≤ K := by exact_mod_cast (show k+1 ≤ K by omega)
    linarith
  obtain ⟨hv,hV,hvErr⟩ := decoded_low_argument p K lam u U hLam hK hu hU hp
  have he := decoded_low_exponential q p L N K γ v V hV hv hL
  have H : (K+1:ℝ)*V = -(bulkLambda k*U^2) := by
    unfold V
    rw [hLam']
    have h : (K+1:ℝ) ≠ 0 := by positivity
    field_simp [h]
  rw [H] at he
  have hEV : |decode p e-E| ≤ eE := by
    have F := mul_le_mul_of_nonneg_left hvErr (show 0 ≤ (n:ℝ)*Real.exp (K+1) by positivity)
    have G := mul_le_mul_of_nonneg_left F (show 0 ≤ (n:ℝ) by positivity)
    change |decode p e-E| ≤ _ at he
    unfold eE eV
    linarith
  have hE₀ : |E| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have h : 0 ≤ bulkLambda k := by unfold bulkLambda; positivity
    exact neg_nonpos.mpr (mul_nonneg h (sq_nonneg _))
  have hE₁ : |decode p e| ≤ 2 := by
    rw [show decode p e=(decode p e-E)+E by ring]
    exact (abs_add_le ..).trans (by linarith)
  have heP : |decode p a-P| ≤ eP :=
    decoded_low_polynomial q p n K k γ u U R (hu.trans (by norm_num)) (hU.trans (by norm_num)) hR
  have hP : |P| ≤ R := by
    let L : List ℝ := List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)
    have H := abs_realHorner U (hU.trans (by norm_num)) L
    have J : realHorner U L = P := by
      unfold L P
      rw [realHorner_coefficients]
      exact Fin.sum_univ_eq_sum_range (fun j => realLowCoefficient k j*U^j) _
    rw [J] at H
    exact H.trans hR
  rw [low_hermite_wave_formula,show multiply p a e = multiply p e a by unfold multiply; rw [mul_comm a e]]
  have HH := decoded_mul_compound p e a E P 2 R eE eP hE₁ hP hEV heP
  rw [mul_comm E P] at HH
  exact HH

end HermiteIntegerEvaluator


open Section5Verified.HermiteProposal

set_option autoImplicit false

namespace HermiteIntegerEvaluator

end HermiteIntegerEvaluator
open HermiteIntegerEvaluator

theorem solution (q p L N K k : ℕ) (γ : ℝ) (lam u : ℤ)
    (X C Z : ℝ) (hLam : 0 ≤ lam) (hLam' : decode p lam = bulkLambda k) (hk : k < K)
    (hu : |decode p u| ≤ 9/10) (hX : |X| ≤ 9/10) (hL : (2:ℝ)*(K+1) ≤ L)
    (hp : (scale p:ℝ)⁻¹ ≤ 1/100)
    (hC : 1 ≤ C) (hK : (K:ℝ)+1 ≤ C) (hCZ : 1 ≤ Z)
    (hCexp : Real.exp ((K:ℝ)+1) ≤ C) (hCT : factorialCoeff ((K:ℝ)+1) L ≤ C)
    (hCoeff : ((List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)).map abs).sum ≤ C)
    (hΔ : |decode p u-X| ≤ 12*Z*(scale p:ℝ)⁻¹) :
    let n := L+N
    let A := constants q p n K γ
    let ε := (scale p:ℝ)⁻¹
    let U := Z^2*((n:ℝ)+1)^2*ε
    let τ := (1/2:ℝ)^N
    let v := -(multiply p lam (square p u))/((K+1:ℕ):ℤ)
    30*C^2*U+2*C*τ ≤ 1 →
    |decode p (multiply p (horner p u (A.lowCoefficients k)) (horner p v A.expCoefficients)) -
      section5_hermite_wave k (2*Real.sqrt (bulkLambda k)*X)| ≤ 60*C^3*U+2*C^2*τ := by
  intro n A ε U τ v hE
  let Δ := |decode p u-X|
  let eV := ((K:ℝ)+2)*ε+2*K*Δ
  let eE := (n:ℝ)*(2*ε+(n:ℝ)*Real.exp ((K:ℝ)+1)*eV)+2*factorialCoeff ((K:ℝ)+1) L*τ
  have he : 0 ≤ ε := by have H := scale_pos p; dsimp [ε]; positivity
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hK' : (K:ℝ) ≤ C := by linarith
  have hk' : (k:ℝ)+1 ≤ C := (by exact_mod_cast (show k+1 ≤ K+1 by omega) : (k:ℝ)+1 ≤ (K:ℝ)+1).trans hK
  obtain ⟨HE,HF⟩ := oscillator_low_coarse_budget Z n ε τ C K k Δ hCZ (by positivity)
    he hτ hC (by positivity) hK' hk' (by positivity) (abs_nonneg _) hΔ
  have hE' : eE ≤ (n:ℝ)*(2*ε+(n:ℝ)*C*eV)+2*C*τ := by
    unfold eE
    gcongr
  have hF := decoded_low_branch_error q p L N K k γ lam u X C hLam hLam' hk hu hX hL hp
    hCoeff (hE'.trans (HE.trans hE))
  exact hF.trans (by
    have H := mul_le_mul_of_nonneg_left hE' (show 0 ≤ C by linarith)
    exact (add_le_add le_rfl H).trans HF)


