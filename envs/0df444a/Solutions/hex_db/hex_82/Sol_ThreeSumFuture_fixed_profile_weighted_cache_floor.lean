-- Prove2me | solution 1 for ThreeSumFuture.fixed_profile_weighted_cache_floor
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T10:00:08.396691+00:00
-- url     : https://prove2.me/submissions/6e574446-e3ae-40d2-9a3b-b1c943712b0d

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace ThreeSumFuture.ProfileBounds

open Finset

def polynomial (t : ℚ) : ℚ :=
  2 * ∑ j ∈ range 26, t^(2*j+1)/(2*(j:ℚ)+1)

def remainder (t : ℚ) : ℚ := 2*t^53/(1-t^2)

theorem normalized (b lo hi : ℚ) (hb : 1 ≤ b)
    (hlo : lo ≤ polynomial ((b-1)/(b+1)))
    (hhi : polynomial ((b-1)/(b+1)) + remainder ((b-1)/(b+1)) ≤ hi) :
    (lo : ℝ) ≤ Real.log (b:ℝ) ∧ Real.log (b:ℝ) ≤ (hi : ℝ) := by
  let t : ℝ := ((b:ℝ)-1)/((b:ℝ)+1)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hd : (0:ℝ) < (b:ℝ)+1 := by linarith
  have h₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb') hd.le
  have h₁ : t < 1 := (div_lt_one hd).mpr (by linarith)
  have hr : (1+t)/(1-t) = (b:ℝ) := by dsimp [t]; field_simp; ring
  have lower := Real.sum_range_le_log_div h₀ h₁ 26
  have upper := Real.log_div_le_sum_range_add h₀ h₁ 26
  rw [hr] at lower upper
  have pm : ((polynomial ((b-1)/(b+1)):ℚ):ℝ) =
      2 * ∑ j ∈ range 26, t^(2*j+1)/(2*(j:ℝ)+1) := by
    unfold polynomial
    push_cast
    rfl
  have er : ((remainder ((b-1)/(b+1)):ℚ):ℝ) = 2*t^53/(1-t^2) := by
    unfold remainder
    push_cast
    rfl
  have hleft : (lo:ℝ) ≤ (polynomial ((b-1)/(b+1)):ℝ) := by exact_mod_cast hlo
  have hright : (polynomial ((b-1)/(b+1)):ℝ)+(remainder ((b-1)/(b+1)):ℝ) ≤ hi := by exact_mod_cast hhi
  rw [pm] at hleft hright
  rw [er] at hright
  norm_num1 at upper
  rw [mul_div_assoc] at hright
  constructor <;> linarith

theorem dyadic (x : ℚ) (k : ℕ) (lo hi a b s t : ℚ)
    (hx : 0 < x) (hscaled : (a:ℝ) ≤ Real.log (((x*2^k:ℚ)):ℝ) ∧
      Real.log (((x*2^k:ℚ)):ℝ) ≤ (b:ℝ))
    (hbase : (s:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (t:ℝ))
    (hl : lo ≤ a-k*t) (hu : b-k*s ≤ hi) :
    (lo:ℝ) ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ) ≤ (hi:ℝ) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  push_cast at hscaled
  rw [Real.log_mul hx'.ne' (by positivity),Real.log_pow] at hscaled
  have dl : (lo:ℝ) ≤ (a:ℝ)-(k:ℝ)*(t:ℝ) := by exact_mod_cast hl
  have du : (b:ℝ)-(k:ℝ)*(s:ℝ) ≤ (hi:ℝ) := by exact_mod_cast hu
  have left := mul_le_mul_of_nonneg_left hbase.1 (Nat.cast_nonneg (α:=ℝ) k)
  have right := mul_le_mul_of_nonneg_left hbase.2 (Nat.cast_nonneg (α:=ℝ) k)
  constructor <;> linarith [hscaled.1,hscaled.2]

end ThreeSumFuture.ProfileBounds

namespace ThreeSumFuture.ProfileBounds
open Finset

theorem finite_gibbs {I : Type*} (s : Finset I) (w a : I → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hs : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, Real.negMulLog (w i)) + (∑ i ∈ s, w i*a i) ≤
      Real.log (∑ i ∈ s, Real.exp (a i)) := by
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t:=s) (w:=w) (p:=fun i => Real.exp (a i)/w i)
    (fun i hi => (hw i hi).le) hs (fun i hi => div_pos (Real.exp_pos _) (hw i hi))
  simp only [smul_eq_mul] at hj
  have target : (∑ i ∈ s, w i*(Real.exp (a i)/w i)) = ∑ i ∈ s, Real.exp (a i) := by
    apply sum_congr rfl
    intro i hi
    field_simp [(hw i hi).ne']
  rw [target] at hj
  rw [← sum_add_distrib]
  apply le_trans (le_of_eq ?_) hj
  apply sum_congr rfl
  intro i hi
  rw [Real.log_div (Real.exp_ne_zero _) (hw i hi).ne',Real.log_exp]
  unfold Real.negMulLog
  ring

end ThreeSumFuture.ProfileBounds

namespace ThreeSumFuture.ProfileBounds
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem log_two : ((69314718055994530933/100000000000000000000) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ((34657359027997265481/50000000000000000000) : ℝ) := by
  have h := normalized 2 (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

theorem log_three : ((54930614433405484287/50000000000000000000) : ℝ) ≤ Real.log (3 : ℝ) ∧ Real.log (3 : ℝ) ≤ ((54930614433405499103/50000000000000000000) : ℝ) := by
  have normalizedArgument := normalized (3*2^0) (54930614433405484287/50000000000000000000) (54930614433405499103/50000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic 3 0 (54930614433405484287/50000000000000000000) (54930614433405499103/50000000000000000000) (54930614433405484287/50000000000000000000) (54930614433405499103/50000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_p0 : ((-10409304462879646281/50000000000000000000) : ℝ) ≤ Real.log ((406027953884819/500000000000000) : ℝ) ∧ Real.log ((406027953884819/500000000000000) : ℝ) ≤ ((-2602326115719911563/12500000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((406027953884819/500000000000000)*2^1) (947189631449907/1953125000000000) (48496109130235238429/100000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (406027953884819/500000000000000) 1 (-10409304462879646281/50000000000000000000) (-2602326115719911563/12500000000000000000) (947189631449907/1953125000000000) (48496109130235238429/100000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_p1 : ((-719159321267062367/390625000000000000) : ℝ) ≤ Real.log ((39662773613067/250000000000000) : ℝ) ∧ Real.log ((39662773613067/250000000000000) : ℝ) ≤ ((-46026196561091991459/25000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((39662773613067/250000000000000)*2^3) (11919683961807813467/50000000000000000000) (23839367923615626963/100000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (39662773613067/250000000000000) 3 (-719159321267062367/390625000000000000) (-46026196561091991459/25000000000000000000) (11919683961807813467/50000000000000000000) (23839367923615626963/100000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_p2 : ((-353040677520306491159/100000000000000000000) : ℝ) ≤ Real.log ((14646498889047/500000000000000) : ℝ) ∧ Real.log ((14646498889047/500000000000000) : ℝ) ≤ ((-88260169380076622739/25000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((14646498889047/500000000000000)*2^6) (62847630815660694613/100000000000000000000) (31423815407830347321/50000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (14646498889047/500000000000000) 6 (-353040677520306491159/100000000000000000000) (-88260169380076622739/25000000000000000000) (62847630815660694613/100000000000000000000) (31423815407830347321/50000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_r0 : ((-9720803931000017609/50000000000000000000) : ℝ) ≤ Real.log ((5793566154963241853138196187/7036874417766400000000000000) : ℝ) ∧ Real.log ((5793566154963241853138196187/7036874417766400000000000000) : ℝ) ≤ ((-486040196550000879/2500000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((5793566154963241853138196187/7036874417766400000000000000)*2^1) (194816836695290999/390625000000000000) (49873110193994495773/100000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (5793566154963241853138196187/7036874417766400000000000000) 1 (-9720803931000017609/50000000000000000000) (-486040196550000879/2500000000000000000) (194816836695290999/390625000000000000) (49873110193994495773/100000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_r1 : ((-189994041129949325431/100000000000000000000) : ℝ) ≤ Real.log ((1315697886276955908177685221/8796093022208000000000000000) : ℝ) ∧ Real.log ((1315697886276955908177685221/8796093022208000000000000000) : ℝ) ≤ ((-37998808225989865063/20000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((1315697886276955908177685221/8796093022208000000000000000)*2^3) (3590022607606853491/20000000000000000000) (4487528259508566871/25000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (1315697886276955908177685221/8796093022208000000000000000) 3 (-189994041129949325431/100000000000000000000) (-37998808225989865063/20000000000000000000) (3590022607606853491/20000000000000000000) (4487528259508566871/25000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_r2 : ((-36079559479508210549/10000000000000000000) : ℝ) ≤ Real.log ((953749768907967101598278181/35184372088832000000000000000) : ℝ) ∧ Real.log ((953749768907967101598278181/35184372088832000000000000000) : ℝ) ≤ ((-360795594795082105287/100000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((953749768907967101598278181/35184372088832000000000000000)*2^6) (27546356770442540141/50000000000000000000) (55092713540885080311/100000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (953749768907967101598278181/35184372088832000000000000000) 6 (-36079559479508210549/10000000000000000000) (-360795594795082105287/100000000000000000000) (27546356770442540141/50000000000000000000) (55092713540885080311/100000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_k10 : ((-265919086531857361053/100000000000000000000) : ℝ) ≤ Real.log ((19704611322379/281474976710656) : ℝ) ∧ Real.log ((19704611322379/281474976710656) : ℝ) ≤ ((-66479771632964340227/25000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((19704611322379/281474976710656)*2^4) (2267957138424152559/20000000000000000000) (1417473211515095353/12500000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (19704611322379/281474976710656) 4 (-265919086531857361053/100000000000000000000) (-66479771632964340227/25000000000000000000) (2267957138424152559/20000000000000000000) (1417473211515095353/12500000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_k11 : ((-7257589949404930537/100000000000000000000) : ℝ) ≤ Real.log ((261770365388277/281474976710656) : ℝ) ∧ Real.log ((261770365388277/281474976710656) : ℝ) ≤ ((-7257589949404930479/100000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((261770365388277/281474976710656)*2^1) (2482285124263584017/4000000000000000000) (31028564053294800227/50000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (261770365388277/281474976710656) 1 (-7257589949404930537/100000000000000000000) (-7257589949404930479/100000000000000000000) (2482285124263584017/4000000000000000000) (31028564053294800227/50000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_k20 : ((-262727897145715475391/50000000000000000000) : ℝ) ≤ Real.log ((735164075635/140737488355328) : ℝ) ∧ Real.log ((735164075635/140737488355328) : ℝ) ≤ ((-525455794291430950521/100000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((735164075635/140737488355328)*2^8) (14530975078262648457/50000000000000000000) (29061950156525296943/100000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (735164075635/140737488355328) 8 (-262727897145715475391/50000000000000000000) (-525455794291430950521/100000000000000000000) (14530975078262648457/50000000000000000000) (29061950156525296943/100000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_k21 : ((-53358859541800879657/20000000000000000000) : ℝ) ≤ Real.log ((9766453423047/140737488355328) : ℝ) ∧ Real.log ((9766453423047/140737488355328) : ℝ) ≤ ((-13339714885450219907/5000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((9766453423047/140737488355328)*2^4) (10464574514973725563/100000000000000000000) (1308071814371715699/12500000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (9766453423047/140737488355328) 4 (-53358859541800879657/20000000000000000000) (-13339714885450219907/5000000000000000000) (10464574514973725563/100000000000000000000) (1308071814371715699/12500000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

theorem log_k22 : ((-7754917274775614361/100000000000000000000) : ℝ) ≤ Real.log ((65117935428323/70368744177664) : ℝ) ∧ Real.log ((65117935428323/70368744177664) : ℝ) ≤ ((-7754917274775614303/100000000000000000000) : ℝ) := by
  have normalizedArgument := normalized ((65117935428323/70368744177664)*2^1) (61559800781218916601/100000000000000000000) (6155980078121891663/10000000000000000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have base := dyadic (65117935428323/70368744177664) 1 (-7754917274775614361/100000000000000000000) (-7754917274775614303/100000000000000000000) (61559800781218916601/100000000000000000000) (6155980078121891663/10000000000000000000) (69314718055994530933/100000000000000000000) (34657359027997265481/50000000000000000000) (by decide +kernel) normalizedArgument (by push_cast; exact log_two) (by decide +kernel) (by decide +kernel)
  push_cast at base
  exact base

def pQ : Fin 3 → ℚ := ![(406027953884819/500000000000000), (39662773613067/250000000000000), (14646498889047/500000000000000)]
def kQ : Fin 3 → Fin 3 → ℚ := ![![1, 0, 0], ![(19704611322379/281474976710656), (261770365388277/281474976710656), 0], ![(735164075635/140737488355328), (9766453423047/140737488355328), (65117935428323/70368744177664)]]
noncomputable def p (i : Fin 3) : ℝ := pQ i
noncomputable def k (i r : Fin 3) : ℝ := kQ i r
noncomputable def rho (r : Fin 3) : ℝ := ∑ j, p j * k j r
noncomputable def H (w : Fin 3 → ℝ) : ℝ := ∑ j, Real.negMulLog (w j)
noncomputable def G : ℝ := ∑ j : Fin 3, p j * Real.log (j.val+1)
noncomputable def C : ℝ := ∑ j : Fin 3, p j * H (k j)
noncomputable def gamma : ℝ := 19202794081847/10000000000000

theorem numeric : 0 < H p ∧ gamma * H p ≤ 2 * H rho ∧
    gamma * H p ≤ 2*H p - G + 2*C := by
  obtain ⟨log_two_lo, log_two_hi⟩ := log_two
  obtain ⟨log_three_lo, log_three_hi⟩ := log_three
  obtain ⟨log_p0_lo, log_p0_hi⟩ := log_p0
  obtain ⟨log_p1_lo, log_p1_hi⟩ := log_p1
  obtain ⟨log_p2_lo, log_p2_hi⟩ := log_p2
  obtain ⟨log_r0_lo, log_r0_hi⟩ := log_r0
  obtain ⟨log_r1_lo, log_r1_hi⟩ := log_r1
  obtain ⟨log_r2_lo, log_r2_hi⟩ := log_r2
  obtain ⟨log_k10_lo, log_k10_hi⟩ := log_k10
  obtain ⟨log_k11_lo, log_k11_hi⟩ := log_k11
  obtain ⟨log_k20_lo, log_k20_hi⟩ := log_k20
  obtain ⟨log_k21_lo, log_k21_hi⟩ := log_k21
  obtain ⟨log_k22_lo, log_k22_hi⟩ := log_k22
  norm_num [H, G, C, p, k, rho, pQ, kQ, gamma, Real.negMulLog, Fin.sum_univ_succ] at *
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end ThreeSumFuture.ProfileBounds

namespace ThreeSumFuture.ProfileBounds
open Finset

noncomputable def shannon {I : Type*} [Fintype I] (w : I → ℝ) : ℝ := ∑ i, Real.negMulLog (w i)

theorem cost_barrier {I R : Type*} [Fintype I] [Fintype R]
    (p : I → ℝ) (K : I → R → ℝ) (row : I → Finset R)
    (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1) (hK : ∀ i r, r ∈ row i → 0 < K i r)
    (hzero : ∀ i r, r ∉ row i → K i r = 0) (htK : ∀ i, ∑ r, K i r = 1)
    (hrho : ∀ r, 0 < ∑ i, p i*K i r)
    (γ G : ℝ) (hH : 0 < shannon p)
    (hB : γ*shannon p ≤ 2*shannon (fun r => ∑ i, p i*K i r))
    (hQ : γ*shannon p ≤ 2*shannon p-G+2*∑ i, p i*shannon (K i))
    (ci : I → ℝ) (co : R → ℝ) (τ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let B := Real.log (∑ r, Real.exp (-u*co r)) + u*τ
    let Q := (∑ i, p i*Real.log (∑ r ∈ row i, Real.exp (-v*(ci i-co r)))) +
      v*((∑ i, p i*ci i)-τ)
    γ ≤ max (2*B/shannon p) ((2*shannon p-G+2*Q)/shannon p) := by
  classical
  dsimp only
  let ρ := fun r => ∑ i, p i*K i r
  have hr : ∑ r, ρ r=1 := by
    unfold ρ
    rw [sum_comm]
    simp_rw [← mul_sum, htK, mul_one]
    exact ht
  by_cases small : (∑ r, ρ r * co r) ≤ τ
  · apply le_trans _ (le_max_left _ _)
    apply (le_div_iff₀ hH).mpr
    have bank := finite_gibbs univ ρ (fun r => -u*co r) (fun r _ => hrho r) hr
    have factor : (∑ r, ρ r*(-u*co r)) = -u*∑ r, ρ r*co r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    rw [factor] at bank
    change shannon ρ + _ ≤ _ at bank
    change γ*shannon p ≤ 2*shannon ρ at hB
    linarith only [hB,bank,mul_le_mul_of_nonneg_left small hu]
  · apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hH).mpr
    have extend (i : I) (f : R → ℝ) (hz : ∀ r, r ∉ row i → f r=0) :
        (∑ r ∈ row i, f r) = ∑ r, f r :=
      sum_subset (subset_univ _) (fun r _ hn => hz r hn)
    let residual := fun i => ∑ r, K i r*(ci i-co r)
    let logZ := fun i => Real.log (∑ r ∈ row i, Real.exp (-v*(ci i-co r)))
    have point (i : I) : shannon (K i)-v*residual i ≤ logZ i := by
      have hi := finite_gibbs (row i) (K i) (fun r => -v*(ci i-co r))
        (hK i) ((extend i (K i) (hzero i)).trans (htK i))
      rw [extend i _ (fun r h => by simp [hzero i r h]),
          extend i _ (fun r h => by simp [hzero i r h])] at hi
      have factor : (∑ r, K i r*(-v*(ci i-co r))) = -v*residual i := by
        unfold residual
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        ring
      rw [factor] at hi
      simpa only [shannon, logZ, neg_mul, sub_eq_add_neg] using hi
    have combined := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) =>
      mul_le_mul_of_nonneg_left (point i) (hp i).le)
    have contract : (∑ i, p i*(shannon (K i)-v*residual i)) =
        (∑ i, p i*shannon (K i))-v*(∑ i, p i*residual i) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [contract] at combined
    have average : (∑ i, p i*residual i) = (∑ i, p i*ci i)-(∑ r, ρ r*co r) := by
      have cost (i : I) : (∑ r, K i r*ci i)=ci i := by rw [← sum_mul,htK,one_mul]
      simp only [residual, mul_sub, sum_sub_distrib, cost, ρ, sum_mul, mul_sum]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro i _
      ring
    rw [average] at combined
    have larger := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge small)) hv
    dsimp [logZ] at combined
    linarith only [hQ,combined,larger]

end ThreeSumFuture.ProfileBounds

open scoped BigOperators
open ThreeSumFuture.ProfileBounds

theorem solution (ci co : Fin 3 → ℝ) (τ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let π : Fin 3 → ℝ := fun i => ((![(406027953884819/500000000000000), (39662773613067/250000000000000), (14646498889047/500000000000000)] : Fin 3 → ℚ) i : ℝ)
    let h := ∑ i, Real.negMulLog (π i)
    let g := ∑ i : Fin 3, π i * Real.log (i.val+1)
    let b := Real.log (∑ r, Real.exp (-u*co r)) + u*τ
    let q := (∑ i, π i*Real.log (∑ r ∈ Finset.univ.filter (fun r : Fin 3 => r ≤ i),
      Real.exp (-v*(ci i-co r)))) + v*((∑ i, π i*ci i)-τ)
    (19202794081847/10000000000000 : ℝ) ≤ max (2*b/h) ((2*h-g+2*q)/h) := by
  let row := fun i : Fin 3 => Finset.univ.filter (fun r : Fin 3 => r ≤ i)
  have hp : ∀ i, 0 < p i := by intro i; fin_cases i <;> norm_num [p,pQ]
  have ht : ∑ i, p i=1 := by norm_num [p,pQ,Fin.sum_univ_succ]
  have hk : ∀ i r, r ∈ row i → 0 < k i r := by
    intro i r h
    have ok : ∀ j a : Fin 3, a ≤ j → (0 : ℚ) < kQ j a := by decide +kernel
    change (0:ℝ) < (kQ i r:ℝ)
    exact_mod_cast ok i r (Finset.mem_filter.mp h).2
  have hz : ∀ i r, r ∉ row i → k i r=0 := by
    intro i r h
    have ok : ∀ j a : Fin 3, ¬a ≤ j → kQ j a = 0 := by decide +kernel
    have hn : ¬r ≤ i := fun hr => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)
    change (kQ i r:ℝ) = 0
    exact_mod_cast ok i r hn
  have hr : ∀ i, ∑ r, k i r=1 := by
    intro i; fin_cases i <;> norm_num [k,kQ,Fin.sum_univ_succ]
  have hm : ∀ r, 0 < ∑ i, p i*k i r := by
    intro r; fin_cases r <;> norm_num [p,k,pQ,kQ,Fin.sum_univ_succ]
  exact cost_barrier p k row hp ht hk hz hr hm gamma G numeric.1
    numeric.2.1 numeric.2.2 ci co τ u v hu hv
