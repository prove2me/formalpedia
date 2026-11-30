-- Prove2me | solution 2 for BddExp3SUM.eq_14_to_16
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:06:04.935653+00:00
-- url     : https://prove2.me/submissions/27d6a942-e37e-4d78-8610-13bf16976118

import Definitions.hex_43.hex_67.Def_BddExp3SUM_Blocks
import Theorems.hex_ea.hex_07.Thm_BddExp3SUM_certificate_parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open BddExp3SUM
set_option maxHeartbeats 2500000
theorem solution {M : ℕ} (hM : 2 ≤ M) :
    ∃ C : ℝ, ∀ n p q : ℕ, 16 ≤ n → M ≤ R M n → p.Prime → p ∣ M →
      (R M n : ℝ) / M < (p ^ q : ℕ) → p ^ q ≤ R M n →
      let n' : ℝ := n
      let R' : ℝ := R M n
      let s' : ℝ := σ M n
      let D' : ℝ := (p ^ q : ℕ)
      let N' : ℝ := NN M n p q
      let g : ℝ := g₀ M
      let A' : ℝ := Acoef M
      -- the room and the legality of the call
      g * n' * √D' / s' ≤ N' ∧ n' ≤ g * n' * √D' / s' ∧
      D' ≤ R' ∧ R' ≤ n' ^ η M ∧ n' ^ η M ≤ N' ^ ((1 : ℝ) / 18) ∧
      D' ^ 18 ≤ N' ∧ D' ^ (1 + γ) ≤ N' ∧
      ((M : ℝ) ^ 2 + 1) * n' / s' ≤ (g' M n : ℝ) ∧
      (⌈A' * n' ^ 2 / s'⌉₊ : ℝ) ≤ (A' + 1) * n' ^ 2 / s' ∧
      -- (14)
      g ^ 2 * n' ^ 2 * √D' / s' ^ 2 ≤ N' ^ 2 / √D' ∧
      g ^ 2 / √(M : ℝ) * (n' ^ 2 / s') ≤ g ^ 2 * n' ^ 2 * √D' / s' ^ 2 ∧
      (A' + 1) * (n' ^ 2 / s') ≤ g ^ 2 / √(M : ℝ) * (n' ^ 2 / s') ∧
      -- the two bounds used for the cost
      ((p ^ ((q + 1) / 2) : ℕ) : ℝ) ≤ √(p * D') ∧
      (g' M n : ℝ) ≤ (g + 1) * n' / s' ∧
      -- (15)
      N' ^ 2 / D' ^ γ ≤ C * (n' ^ 2 * R' ^ (1 - γ) / s' ^ 2) ∧
      n' ^ 2 * R' ^ (1 - γ) / s' ^ 2 ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      -- the costs covered by (15)
      N' * D' ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      n' * √(p * D') ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      n' ^ 2 / s' ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      -- (16)
      s' ^ 2 * n' ^ 2 / R' + s' ≤ C * (n' ^ 2 * R' ^ (-γ / 2)) ∧
      -- the saving
      n' ^ 2 * R' ^ (-γ / 2) ≤ C * n' ^ (2 - δ M) := by

  let M' : ℝ := M
  let G : ℝ := g₀ M
  let A : ℝ := Acoef M
  let cf : ℝ := 10 * (G + 1) ^ 2 * M' ^ 2
  refine ⟨cf, ?_⟩
  intro n p q hn hRM hp hpM hdmin hdmax
  dsimp only
  let n' : ℝ := n
  let R' : ℝ := R M n
  let s' : ℝ := σ M n
  let D' : ℝ := (p ^ q : ℕ)
  let N' : ℝ := NN M n p q
  let P : ℝ := (p ^ ((q+1)/2) : ℕ)
  let Q : ℝ := g' M n
  have hM2 : 2 ≤ M' := by change (2:ℝ) ≤ (M:ℝ); exact_mod_cast hM
  have hM0 : 0 < M' := by linarith
  have hM1 : 1 ≤ M' := by linarith
  have hn1 : 1 ≤ n' := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < n' := lt_of_lt_of_le zero_lt_one hn1
  have hR1 : 1 ≤ R' := by
    change (1:ℝ) ≤ (R M n:ℝ)
    exact_mod_cast (show 1 ≤ R M n by omega)
  have hR0 : 0 < R' := lt_of_lt_of_le zero_lt_one hR1
  have hd1 : 1 ≤ D' := by
    change (1:ℝ) ≤ ((p^q:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ p^q from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
  have hd0 : 0 < D' := lt_of_lt_of_le zero_lt_one hd1
  have hDle : D' ≤ R' := by
    change ((p^q:ℕ):ℝ) ≤ (R M n:ℝ)
    exact_mod_cast hdmax
  have hpM' : (p:ℝ) ≤ M' := by
    change (p:ℝ) ≤ (M:ℝ)
    exact_mod_cast Nat.le_of_dvd (show 0 < M by omega) hpM
  have hMD : R' ≤ M' * D' := by
    have hlt : R' / M' < D' := hdmin
    nlinarith only [(div_lt_iff₀ hM0).mp hlt]
  have hcParams := BddExp3SUM.certificate_parameters hM hn hRM (fun _ => ⌈n' ^ ((1:ℝ)/4)⌉₊)
    (Nat.le_ceil _)
  have hRlow : n' ^ η M / 2 ≤ R' := hcParams.1.1
  have hRup : R' ≤ n' ^ η M := hcParams.1.2
  have hsLow : R' ^ α / 2 ≤ s' := hcParams.2.1.1
  have hsUp : s' ≤ R' ^ α := hcParams.2.1.2.1
  have hsRoot : s' ≤ √R' := hsUp.trans hcParams.2.1.2.2
  have hα : (0:ℝ) ≤ α := by norm_num [α,γ]
  have hα_half : α ≤ (1/2:ℝ) := by norm_num [α,γ]
  have hs1 : 1 ≤ s' := by
    change (1:ℝ) ≤ (σ M n:ℝ)
    have hFloor : 1 ≤ σ M n := Nat.le_floor (by
      simpa only [Nat.cast_one, R'] using (Real.one_le_rpow hR1 hα))
    exact_mod_cast hFloor
  have hs0 : 0 < s' := lt_of_lt_of_le zero_lt_one hs1
  have hEta : η M ≤ (1/18:ℝ) := min_le_left _ _
  have hR18 : R' ^ (18:ℝ) ≤ n' := by
    have hr : R' ≤ n' ^ (1/18:ℝ) := hRup.trans (Real.rpow_le_rpow_of_exponent_le hn1 hEta)
    calc
      _ ≤ (n' ^ (1/18:ℝ)) ^ (18:ℝ) := Real.rpow_le_rpow hR0.le hr (by norm_num)
      _ = n' := by rw [← Real.rpow_mul hn0.le]; norm_num
  have hR_n : R' ≤ n' := by
    calc
      R' = R' ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ R' ^ (18:ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ ≤ n' := hR18
  have hsrR : √R' ≤ R' := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hR1 (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hsn : s' ≤ n' := (hsRoot.trans hsrR).trans hR_n
  have hn_s : 1 ≤ n'/s' := (le_div_iff₀ hs0).2 (by simpa using hsn)
  have hn2_s : 1 ≤ n'^2/s' := (le_div_iff₀ hs0).2 (by
    have h := mul_le_mul_of_nonneg_left hn1 hn0.le
    rw [mul_one, ← pow_two] at h
    simpa using hsn.trans h)
  have ha0 : 0 ≤ A := by unfold A; positivity
  have hb0 : (b₀ M : ℝ) = M'^2 + 1 := by unfold b₀ M'; push_cast; ring
  have hG : G = M' * (A + (b₀ M : ℝ) + 3) := by unfold G g₀ A M'; push_cast; ring
  have hgM : M' ≤ G := by
    rw [hG,hb0]
    have hir : 1 ≤ A + (M'^2 + 1) + 3 := by nlinarith [sq_nonneg M']
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hir hM0.le
  have hg1 : 1 ≤ G := hM1.trans hgM
  have hg0 : 0 < G := lt_of_lt_of_le zero_lt_one hg1
  have hbG : (b₀ M : ℝ) ≤ G := by
    rw [hG,hb0]
    have hh : M'^2 + 1 ≤ A + (M'^2 + 1) + 3 := by linarith
    have hk := mul_le_mul_of_nonneg_right hM1 (show 0 ≤ A + (M'^2 + 1) + 3 by positivity)
    exact hh.trans (by simpa using hk)
  have hgA : A + 1 ≤ G := by
    rw [hG,hb0]
    have hh : A + 1 ≤ A + (M'^2 + 1) + 3 := by nlinarith [sq_nonneg M']
    have hk := mul_le_mul_of_nonneg_right hM1 (show 0 ≤ A + (M'^2 + 1) + 3 by positivity)
    exact hh.trans (by simpa using hk)
  have hMroot1 : √M' ≤ M' := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hM1 (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hMroot0 : 0 < √M' := Real.sqrt_pos.2 hM0
  have hsMD : s' ≤ √M' * √D' := by
    exact hsRoot.trans ((Real.sqrt_le_sqrt hMD).trans_eq (Real.sqrt_mul hM0.le _))
  have hsG : s' ≤ G * √D' := hsMD.trans (mul_le_mul_of_nonneg_right (hMroot1.trans hgM) (Real.sqrt_nonneg _))
  have hP0 : 0 < P := by
    unfold P
    exact_mod_cast (pow_pos hp.pos ((q+1)/2))
  have hPnat : P ^ 2 = ((p ^ (2 * ((q+1)/2)) : ℕ) : ℝ) := by
    unfold P
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_comm ((q+1)/2) 2]
  have hPl : √ D' ≤ P := by
    have hsquare : D' ≤ P^2 := by
      rw [hPnat]
      unfold D'
      exact_mod_cast Nat.pow_le_pow_right hp.pos (show q ≤ 2*((q+1)/2) by omega)
    nlinarith only [hsquare, Real.sq_sqrt hd0.le, Real.sqrt_nonneg D', hP0.le]
  have hPu : P ≤ √((p:ℝ)*D') := by
    have hsquare : P^2 ≤ (p:ℝ)*D' := by
      rw [hPnat]
      unfold D'
      rw [← Nat.cast_mul, ← pow_succ']
      exact_mod_cast Nat.pow_le_pow_right hp.pos (show 2*((q+1)/2) ≤ q+1 by omega)
    have hpd : 0 ≤ (p:ℝ)*D' := mul_nonneg (by positivity) hd0.le
    nlinarith only [hsquare, Real.sq_sqrt hpd, Real.sqrt_nonneg ((p:ℝ)*D'), hP0.le]
  have hN : N' = Q * P := by unfold N' NN Q P; push_cast; ring
  have hqL : G*n'/s' ≤ Q := Nat.le_ceil _
  have hqU : Q ≤ (G+1)*n'/s' := by
    have he : Q < G*n'/s'+1 := Nat.ceil_lt_add_one (by positivity)
    have heq : (G+1)*n'/s' = G*n'/s'+n'/s' := by ring
    rw [heq]
    linarith only [he,hn_s]
  have hroom : G*n'*√D'/s' ≤ N' := by
    rw [hN]
    calc
      _ = (G*n'/s')*√D' := by ring
      _ ≤ Q*P := mul_le_mul hqL hPl (Real.sqrt_nonneg _) (by unfold Q; positivity)
  have hroomn : n' ≤ G*n'*√D'/s' := by
    apply (le_div_iff₀ hs0).2
    nlinarith only [mul_le_mul_of_nonneg_left hsG hn0.le]
  have hnN : n' ≤ N' := hroomn.trans hroom
  have hN0 : 0 < N' := hn0.trans_le hnN
  have hLegal : n'^η M ≤ N'^((1:ℝ)/18) :=
    (Real.rpow_le_rpow_of_exponent_le hn1 hEta).trans
      (Real.rpow_le_rpow hn0.le hnN (by norm_num))
  have hD18 : D' ^ (18:ℝ) ≤ N' := by
    have h := Real.rpow_le_rpow hd0.le (hDle.trans (hRup.trans hLegal)) (show 0 ≤ (18:ℝ) by norm_num)
    simpa [← Real.rpow_mul hN0.le] using h
  have hdγ : D' ^ (1+γ) ≤ N' :=
    (Real.rpow_le_rpow_of_exponent_le hd1 (show 1+γ ≤ (18:ℝ) by norm_num [γ])).trans hD18
  have hRows : (M'^2+1)*n'/s' ≤ Q := by
    rw [← hb0]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbG hn0.le) hs0.le).trans hqL
  have hWanted : (⌈A*n'^2/s'⌉₊:ℝ) ≤ (A+1)*n'^2/s' := by
    have hl := Nat.ceil_lt_add_one (show 0 ≤ A*n'^2/s' by positivity)
    have heq : (A+1)*n'^2/s' = A*n'^2/s'+n'^2/s' := by ring
    rw [heq]
    linarith only [hl,hn2_s]
  have h14a : G^2*n'^2*√D'/s'^2 ≤ N'^2/√D' := by
    have hr := pow_le_pow_left₀ (show 0 ≤ G*n'*√D'/s' by positivity) hroom 2
    apply (le_div_iff₀ (Real.sqrt_pos.2 hd0)).2
    have heq : (G*n'*√D'/s')^2 = G^2*n'^2*√D'/s'^2*√D' := by ring
    rwa [heq] at hr
  have h14b : G^2/√M' * (n'^2/s') ≤ G^2*n'^2*√D'/s'^2 := by
    have hmul := mul_le_mul_of_nonneg_left hsMD (show 0 ≤ G^2*n'^2 by positivity)
    have hmul' := mul_le_mul_of_nonneg_right hmul hs0.le
    calc
      _ = (G^2*n'^2)/(√M'*s') := by ring
      _ ≤ _ := (div_le_div_iff₀ (mul_pos hMroot0 hs0) (pow_pos hs0 2)).2 (by
        nlinarith only [hmul'])
  have h14c : (A+1)*(n'^2/s') ≤ G^2/√M'*(n'^2/s') := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (le_div_iff₀ hMroot0).2
    simpa [pow_two] using mul_le_mul hgA (hMroot1.trans hgM) (Real.sqrt_nonneg _) hg0.le
  have hgplus : 1 ≤ G+1 := by linarith
  have hG2 : G+1 ≤ (G+1)^2 := by
    have hh := mul_le_mul_of_nonneg_left hgplus (show 0 ≤ G+1 by linarith)
    simpa [pow_two] using hh
  have hM2sq : M' ≤ M'^2 := by
    have hh := mul_le_mul_of_nonneg_left hM1 hM0.le
    simpa [pow_two] using hh
  have hCmain : (G+1)^2*M' ≤ cf := by
    have hh := mul_le_mul_of_nonneg_left hM2sq (show 0 ≤ (G+1)^2 by positivity)
    calc
      _ ≤ (G+1)^2*M'^2 := hh
      _ ≤ cf := by unfold cf; nlinarith only [mul_nonneg (sq_nonneg (G+1)) (sq_nonneg M')]
  have hCcoarse : (G+1)*M' ≤ cf :=
    (mul_le_mul_of_nonneg_right hG2 hM0.le).trans hCmain
  have hMraw : M' ≤ (G+1)*M' := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hgplus hM0.le)
  have hCM : M' ≤ cf := hMraw.trans hCcoarse
  have hCf : 4 ≤ cf := by
    have hh := mul_le_mul (show 1 ≤ (G+1)^2 by linarith only [hG2,hgplus])
      (show 1 ≤ M'^2 by linarith only [hM1,hM2sq]) zero_le_one (by positivity)
    unfold cf
    nlinarith only [hh]
  have hgamma : 0 ≤ γ/2 := by norm_num [γ]
  have hone_gamma : 0 ≤ 1-γ := by norm_num [γ]
  have hDpower0 : 0 < D'^γ := Real.rpow_pos_of_pos hd0 _
  have hV0 : 0 < R'^(-γ/2) := Real.rpow_pos_of_pos hR0 _
  let V := n'^2*R'^(-γ/2)
  have hv : 0 ≤ V := by unfold V; positivity
  have hNu : N' ≤ ((G+1)*n'/s')*√((p:ℝ)*D') := by
    rw [hN]
    exact mul_le_mul hqU hPu hP0.le (by positivity)
  have hpD0 : 0 ≤ (p:ℝ)*D' := by positivity
  have hNsquare : N'^2 ≤ (G+1)^2*n'^2*(p:ℝ)*D'/s'^2 := by
    calc
      _ ≤ (((G+1)*n'/s')*√((p:ℝ)*D'))^2 := pow_le_pow_left₀ hN0.le hNu 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hpD0]; ring
  have h15a : N'^2/D'^γ ≤ cf*(n'^2*R'^(1-γ)/s'^2) := by
    have hDsplit : D'^γ * D'^(1-γ) = D' := by
      rw [← Real.rpow_add hd0, show γ+(1-γ) = 1 by ring, Real.rpow_one]
    have hDexp := Real.rpow_le_rpow hd0.le hDle hone_gamma
    calc
      _ ≤ ((G+1)^2*n'^2*(p:ℝ)*D'/s'^2)/D'^γ :=
        div_le_div_of_nonneg_right hNsquare hDpower0.le
      _ = ((G+1)^2*(p:ℝ))*(n'^2*D'^(1-γ)/s'^2) := by
        nth_rw 1 [← hDsplit]
        field_simp <;> ring
      _ ≤ ((G+1)^2*M')*(n'^2*R'^(1-γ)/s'^2) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hpM' (by positivity)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDexp (by positivity)) (by positivity)
        · positivity
        · positivity
      _ ≤ _ := mul_le_mul_of_nonneg_right hCmain (by positivity)
  have hPair (R : ℝ) (hR : 0 < R) : (R^α) ^ (2:ℕ) = R^(2*α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num [mul_comm]
  have hSigSqLow : R'^(2*α) ≤ 4*s'^2 := by
    have h1 := (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).mp hsLow
    have h2 := pow_le_pow_left₀ (show 0 ≤ R'^α by positivity) h1 2
    rw [hPair R' hR0] at h2
    nlinarith only [h2]
  have hSigSqUp : s'^2 ≤ R'^(2*α) := by
    rw [← hPair R' hR0]
    exact pow_le_pow_left₀ hs0.le hsUp 2
  have hRsplit : R'^(1-γ) = R'^(2*α)*R'^(-γ/2) := by
    rw [← Real.rpow_add hR0]
    congr 1
    unfold α
    ring
  have hRsplit' : R'^(2*α) = R'*R'^(-γ/2) := by
    have he := Real.rpow_add hR0 (1:ℝ) (-γ/2)
    rw [Real.rpow_one] at he
    rw [← he]
    congr 1
    unfold α
    ring
  have h15b : n'^2*R'^(1-γ)/s'^2 ≤ cf*V := by
    calc
      _ = R'^(2*α) * V / s'^2 := by rw [hRsplit]; unfold V; ring
      _ ≤ (4*s'^2)*V/s'^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSigSqLow hv) (by positivity)
      _ = 4*V := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCf hv
  have hRinv : R'^(γ/2)*R'^(-γ/2) = 1 := by
    rw [← Real.rpow_add hR0, show γ/2+(-γ/2) = 0 by ring, Real.rpow_zero]
  have hR2scale : R'^2 ≤ n'*R'^(-γ/2) := by
    have hh : R'^2 * R'^(γ/2) ≤ n' := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR0]
      exact (Real.rpow_le_rpow_of_exponent_le hR1
        (show (2:ℝ)+γ/2≤18 by norm_num [γ])).trans hR18
    have hm := mul_le_mul_of_nonneg_right hh hV0.le
    rwa [mul_assoc,hRinv,mul_one] at hm
  have hPd : √((p:ℝ)*D') ≤ M'*R' := by
    have hpd1 : 1 ≤ (p:ℝ)*D' := by
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp.ne_zero)
      simpa using mul_le_mul hp1 hd1 zero_le_one (show 0 ≤ (p:ℝ) by positivity)
    have hh : √((p:ℝ)*D') ≤ (p:ℝ)*D' := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hpd1
        (show (1/2:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _)
    exact hh.trans (mul_le_mul hpM' hDle hd0.le hM0.le)
  have hNcoarse : N' ≤ (G+1)*M'*n'*R' := by
    have hqs : (G+1)*n'/s' ≤ (G+1)*n' :=
      (div_le_iff₀ hs0).2 (by simpa using
        mul_le_mul_of_nonneg_left hs1 (show 0 ≤ (G+1)*n' by positivity))
    calc
      _ ≤ ((G+1)*n'/s')*√((p:ℝ)*D') := hNu
      _ ≤ ((G+1)*n')*(M'*R') :=
        mul_le_mul hqs hPd (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hCostND : N'*D' ≤ cf*V := by
    calc
      _ ≤ ((G+1)*M'*n'*R')*R' := mul_le_mul hNcoarse hDle hd0.le (by positivity)
      _ = ((G+1)*M'*n')*R'^2 := by ring
      _ ≤ ((G+1)*M'*n')*(n'*R'^(-γ/2)) :=
        mul_le_mul_of_nonneg_left hR2scale (by positivity)
      _ = ((G+1)*M')*V := by unfold V; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCcoarse hv
  have hR_nR : R' ≤ n'*R'^(-γ/2) := by
    have he := mul_le_mul_of_nonneg_left hR1 hR0.le
    rw [← pow_two, mul_one] at he
    exact he.trans hR2scale
  have hCostPD : n'*√((p:ℝ)*D') ≤ cf*V := by
    calc
      _ ≤ n'*(M'*R') := mul_le_mul_of_nonneg_left hPd hn0.le
      _ = (M'*n')*R' := by ring
      _ ≤ (M'*n')*(n'*R'^(-γ/2)) := mul_le_mul_of_nonneg_left hR_nR (by positivity)
      _ = M'*V := by unfold V; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCM hv
  have hCostS : n'^2/s' ≤ cf*V := by
    have hs' : R'^α ≤ 2*s' := by
      rw [mul_comm]
      exact (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).mp hsLow
    have hh : R'^(γ/2) ≤ 2*s' :=
      (Real.rpow_le_rpow_of_exponent_le hR1 (show γ/2≤α by norm_num [α,γ])).trans hs'
    have hm := mul_le_mul_of_nonneg_right hh hV0.le
    rw [hRinv] at hm
    calc
      _ ≤ 2*V := by
        apply (div_le_iff₀ hs0).2
        have hn := mul_le_mul_of_nonneg_left hm (show 0 ≤ n'^2 by positivity)
        unfold V
        nlinarith only [hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCf]) hv
  have hCostMix : s'^2*n'^2/R'+s' ≤ cf*V := by
    have hA₁ : s'^2*n'^2/R' ≤ V := by
      apply (div_le_iff₀ hR0).2
      have hm := mul_le_mul_of_nonneg_right hSigSqUp (show 0 ≤ n'^2 by positivity)
      rw [hRsplit'] at hm
      unfold V
      nlinarith only [hm]
    have hA₂ : s' ≤ V := by
      have h1 := mul_le_mul_of_nonneg_left hn1 hn0.le
      rw [← pow_two, mul_one] at h1
      exact ((hsRoot.trans hsrR).trans hR_nR).trans (mul_le_mul_of_nonneg_right h1 hV0.le)
    calc
      _ ≤ V+V := add_le_add hA₁ hA₂
      _ = 2*V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCf]) hv
  have hFinal : V ≤ cf*n'^(2-δ M) := by
    have heta : n'^η M ≤ 2*R' := by
      simpa [mul_comm] using (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).mp hRlow
    have hpower : n'^(δ M) ≤ 2*R'^(γ/2) := by
      have hpow := Real.rpow_le_rpow (show 0≤n'^η M by positivity) heta hgamma
      have hδ : η M*(γ/2)=δ M := by unfold δ; ring
      rw [← Real.rpow_mul hn0.le, hδ, Real.mul_rpow (by norm_num : (0:ℝ)≤2) hR0.le] at hpow
      have htwo : (2:ℝ)^(γ/2) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
          (by norm_num [γ] : γ/2≤1)).trans_eq (Real.rpow_one _)
      exact hpow.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
    have hneg : R'^(-γ/2) ≤ 2*n'^(-δ M) := by
      rw [show -γ/2 = -(γ/2) by ring, Real.rpow_neg hR0.le, Real.rpow_neg hn0.le,
        inv_eq_one_div, inv_eq_one_div, mul_one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hpower)
    calc
      V ≤ n'^2*(2*n'^(-δ M)) := mul_le_mul_of_nonneg_left hneg (by positivity)
      _ = 2*n'^(2-δ M) := by
        rw [show n'^2 = n'^(2:ℝ) by norm_num [Real.rpow_natCast],
          mul_left_comm, ← Real.rpow_add hn0, show (2:ℝ)+(-δ M)=2-δ M by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCf]) (by positivity)
  have hD18nat : D' ^ (18 : ℕ) ≤ N' := by
    have he : (18:ℝ) = ((18:ℕ):ℝ) := by norm_num
    rw [he, Real.rpow_natCast] at hD18
    exact hD18
  exact ⟨hroom,hroomn,hDle,hRup,hLegal,hD18nat,hdγ,hRows,hWanted,h14a,h14b,h14c,
    hPu,hqU,h15a,h15b,hCostND,hCostPD,hCostS,hCostMix,hFinal⟩



