-- Prove2me | solution 1 for GRH.power_cancellation_iff_square_order_tests_on_disjoint_logarithmic_windows
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T12:23:57.156238+00:00
-- url     : https://prove2.me/submissions/6376f20b-0dca-4393-b5dd-e7153489e1ec

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology

private noncomputable def term (x : ℝ) (k : ℕ) := x^k/(k.factorial:ℝ)
private theorem termPos {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ term x k :=
  div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)

private theorem step (x : ℝ) (k : ℕ) : term x (k+1)=term x k*(x/((k:ℝ)+1)) := by
  unfold term;rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_eq_mul_inv,mul_inv_rev];ring

private theorem increasing {x : ℝ} (hx : 0 ≤ x) {i s : ℕ} (his : i ≤ s) (hs : (s:ℝ) ≤ x) :
    term x i ≤ term x s := by
  induction s,his using Nat.le_induction with
  | base => rfl
  | succ s _ ih =>
    have h : 1 ≤ x/((s:ℝ)+1) := (one_le_div (by positivity)).2 (by simpa only [Nat.cast_succ] using hs)
    apply (ih (by push_cast at hs;linarith)).trans
    rw [step];exact le_mul_of_one_le_right (termPos hx _) h

private theorem decreasing {x : ℝ} (hx : 0 ≤ x) {s i : ℕ} (hsi : s ≤ i) (hs : x ≤ (s:ℝ)+1) :
    term x i ≤ term x s := by
  induction i,hsi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have hh : (s:ℝ) ≤ i := by exact_mod_cast hi
    rw [step];apply le_trans _ ih
    exact mul_le_of_le_one_right (termPos hx _) ((div_le_one (by positivity)).2 (by linarith))

private theorem middle {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) {s i : ℕ} (hi : s ≤ i)
    (hs : x ≤ A*((s:ℝ)+1)) : term x i ≤ term x s*A^(i-s) := by
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hsi ih =>
    have h : (s:ℝ) ≤ i := by exact_mod_cast hsi
    have hr : x/((i:ℝ)+1) ≤ A := (div_le_iff₀ (by positivity)).2 (hs.trans (mul_le_mul_of_nonneg_left (by linarith) hA))
    rw [step,show i+1-s=i-s+1 by omega,pow_succ,←mul_assoc]
    exact mul_le_mul ih hr (by positivity) (mul_nonneg (termPos hx _) (pow_nonneg hA _))

-- Within its square-order window one Taylor term is within a fixed factor
-- of the largest Taylor term, uniformly over every order and every height.
private theorem maximumTerm (x : ℝ) (j : ℕ) (hx : 0 ≤ x)
    (hlo : (j:ℝ)^2 ≤ x) (hhi : x < ((j:ℝ)+1)^2) (i : ℕ) :
    term x i ≤ term x (j^2)*Real.exp 4 := by
  let m := j^2+2*j
  let A := Real.exp (2*(j:ℝ)/((j:ℝ)^2+1))
  have den : 0 < (j:ℝ)^2+1 := by positivity
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  have hE : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have ha : x ≤ A*(((j^2:ℕ):ℝ)+1) := by
    have hh := Real.add_one_le_exp (2*(j:ℝ)/((j:ℝ)^2+1))
    have hmul := mul_le_mul_of_nonneg_right hh den.le
    have hz : (2*(j:ℝ)/((j:ℝ)^2+1)+1)*((j:ℝ)^2+1) = ((j:ℝ)+1)^2 := by field_simp;ring
    push_cast;linarith only [hhi,hz,hmul]
  have hpow : A^(2*j) ≤ Real.exp 4 := by
    dsimp [A];rw [←Real.exp_nat_mul];apply Real.exp_le_exp.2
    push_cast;rw [←mul_div_assoc,div_le_iff₀ den];nlinarith [sq_nonneg (j:ℝ)]
  have hmid (k : ℕ) (h1 : j^2 ≤ k) (h2 : k ≤ m) : term x k ≤ term x (j^2)*Real.exp 4 := by
    apply (middle hx (zero_le_one.trans hA) h1 ha).trans
    apply mul_le_mul_of_nonneg_left _ (termPos hx _)
    exact (pow_le_pow_right₀ hA (by dsimp [m] at h2;omega : k-j^2 ≤ 2*j)).trans hpow
  by_cases left : i ≤ j^2
  · exact (increasing hx left (by exact_mod_cast hlo)).trans (le_mul_of_one_le_right (termPos hx _) hE)
  by_cases right : i ≤ m
  · exact hmid i (le_of_not_ge left) right
  have hm : x ≤ (m:ℝ)+1 := by dsimp [m];push_cast;nlinarith only [hhi]
  exact (decreasing hx (le_of_not_ge right) hm).trans (hmid m (by dsimp [m];omega) le_rfl)

private theorem kernel (x : ℝ) (j : ℕ) (hx : 0 ≤ x)
    (hlo : (j:ℝ)^2 ≤ x) (hhi : x < ((j:ℝ)+1)^2) (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    Real.exp (u*x) ≤ term x (j^2)*(Real.exp 4/(1-u)) := by
  let A := term x (j^2)*Real.exp 4
  have he := NormedSpace.expSeries_div_hasSum_exp (u*x)
  rw [←Real.exp_eq_exp_ℝ] at he
  have geo := (summable_geometric_of_lt_one hu hu1).mul_left A
  have cut := Summable.tsum_le_tsum (f:=fun k : ℕ => (u*x)^k/(k.factorial:ℝ))
    (g:=fun k : ℕ => A*u^k) (fun k => by
      have h := mul_le_mul_of_nonneg_right (maximumTerm x j hx hlo hhi k) (pow_nonneg hu k)
      change _ ≤ (term x (j^2)*Real.exp 4)*u^k
      rw [mul_pow];dsimp [term] at h ⊢;linarith only [h,show u^k*x^k/(k.factorial:ℝ)=(x^k/(k.factorial:ℝ))*u^k by ring]) he.summable geo
  rw [he.tsum_eq,tsum_mul_left,tsum_geometric_of_lt_one hu hu1] at cut
  exact cut.trans_eq (by dsimp [A];ring)

private theorem window (x : ℝ) (hx : 0 ≤ x) :
    ∃ j : ℕ, (j:ℝ)^2 ≤ x ∧ x < ((j:ℝ)+1)^2 := by
  let n := ⌊x⌋₊
  let j := n.sqrt
  have lo : j^2 ≤ n := Nat.sqrt_le' n
  have hi : n+1 ≤ (j+1)^2 := Nat.lt_succ_sqrt' n
  refine ⟨j,(show (j:ℝ)^2 ≤ (n:ℝ) by exact_mod_cast lo).trans (Nat.floor_le hx),?_⟩
  exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hi)

private noncomputable def height (n : ℕ) := Real.log ((n:ℝ)+1)/2
private noncomputable def relative (F : ℕ → ℝ) (n : ℕ) := |F n|/((n:ℝ)+1)

private theorem heightPos (n : ℕ) : 0 ≤ height n :=
  div_nonneg (Real.log_nonneg (by simp)) (by norm_num)

private theorem relativePos (F : ℕ → ℝ) (n : ℕ) : 0 ≤ relative F n :=
  div_nonneg (abs_nonneg _) (by positivity)

private theorem normalized (F : ℕ → ℝ) (σ C : ℝ) (n : ℕ) :
    |F n| ≤ C*((n:ℝ)+1)^σ ↔ relative F n*Real.exp ((2*(1-σ))*height n) ≤ C := by
  let x := (n:ℝ)+1
  have hx : 0 < x := by dsimp [x];positivity
  have hz : Real.exp ((2*(1-σ))*height n)=x^(1-σ) := by
    rw [Real.rpow_def_of_pos hx];congr 1;dsimp [height,x];ring
  have prod : x^σ*x^(1-σ)=x := by rw [←Real.rpow_add hx,show σ+(1-σ)=1 by ring,Real.rpow_one]
  have eq : relative F n*x^(1-σ)=|F n|/x^σ := by
    change |F n|/x*x^(1-σ)=_
    calc _ = |F n|/(x^σ*x^(1-σ))*x^(1-σ) := by rw [prod]
      _ = _ := by field_simp [(Real.rpow_pos_of_pos hx σ).ne',(Real.rpow_pos_of_pos hx (1-σ)).ne']
  rw [hz,eq,div_le_iff₀ (Real.rpow_pos_of_pos hx σ)]

theorem solution (F : ℕ → ℝ) :
    (∀ σ : ℝ, 1/2 < σ → σ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
        |F N| ≤ C*((N:ℝ)+1)^σ) ↔
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j N : ℕ,
      (j:ℝ)^2 ≤ Real.log ((N:ℝ)+1)/2 → Real.log ((N:ℝ)+1)/2 < ((j:ℝ)+1)^2 →
      |F N|/((N:ℝ)+1) * ((Real.log ((N:ℝ)+1)/2)^(j^2)/((j^2).factorial:ℝ)) ≤
        C*Real.exp ((j:ℝ)^2/((m:ℝ)+1))) := by
  constructor
  · intro H m
    let d := (m:ℝ)+1
    have hd : 1 ≤ d := by dsimp [d];simp
    have hp : 0 < d := by linarith
    let e := 1/(4*d)
    have ep : 0 < e := by dsimp [e];positivity
    have e1 : e < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    let σ := (1+e)/2
    obtain ⟨C,hC,hF⟩ := H σ (by dsimp [σ];linarith) (by dsimp [σ];linarith)
    refine ⟨C*Real.exp 1,mul_nonneg hC (Real.exp_pos _).le,fun j n _ hhi => ?_⟩
    let x := height n
    have hx : 0 ≤ x := heightPos n
    have bx := (normalized F σ C n).1 (hF n)
    have he : 2*(1-σ)=1-e := by dsimp [σ];ring
    rw [he] at bx
    change relative F n*Real.exp ((1-e)*x) ≤ C at bx
    have hxi : x ≤ 2*(j:ℝ)^2+2 := by change x < _ at hhi;nlinarith only [hhi,sq_nonneg ((j:ℝ)-1)]
    have hs : e*x ≤ (j:ℝ)^2/d+1 := by
      have eq : ((j:ℝ)^2/d+1)*(4*d)=4*(j:ℝ)^2+4*d := by field_simp
      rw [show e*x=x/(4*d) by dsimp only [e];ring,div_le_iff₀ (by positivity),eq]
      nlinarith only [hxi,hd,sq_nonneg (j:ℝ)]
    have hterm := Real.pow_div_factorial_le_exp x hx (j^2)
    change relative F n*term x (j^2) ≤ (C*Real.exp 1)*Real.exp ((j:ℝ)^2/d)
    calc _ ≤ relative F n*Real.exp x := mul_le_mul_of_nonneg_left hterm (relativePos _ _)
      _ = (relative F n*Real.exp ((1-e)*x))*Real.exp (e*x) := by rw [mul_assoc,←Real.exp_add,show (1-e)*x+e*x=x by ring]
      _ ≤ C*Real.exp ((j:ℝ)^2/d+1) := mul_le_mul bx (Real.exp_le_exp.2 hs) (Real.exp_pos _).le hC
      _ = _ := by rw [Real.exp_add];ring
  · intro H σ hσ hσ1
    let a := 2*(1-σ)
    let u := (1+a)/2
    have ap : 0 < a := by dsimp [a];linarith
    have a1 : a < 1 := by dsimp [a];linarith
    have au : a < u := by dsimp [u];linarith
    have u1 : u < 1 := by dsimp [u];linarith
    obtain ⟨m,hm⟩ := exists_nat_ge (1/(u-a))
    have hm0 : 0 < (m:ℝ)+1 := by positivity
    have hr : 1/((m:ℝ)+1) ≤ u-a := by
      have hh := (div_le_iff₀ (sub_pos.mpr au)).1 hm
      apply (div_le_iff₀ hm0).2;nlinarith only [hh,au]
    obtain ⟨C,hC,hrow⟩ := H m
    let D := Real.exp 4/(1-u)
    have hD : 0 ≤ D := div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr u1.le)
    refine ⟨C*D,mul_nonneg hC hD,fun n => (normalized F σ (C*D) n).2 ?_⟩
    let x := height n
    have hx : 0 ≤ x := heightPos n
    obtain ⟨j,hlo,hhi⟩ := window x hx
    have hK := kernel x j hx hlo hhi u ((ap.trans au).le) u1
    have hJ := hrow j n hlo hhi
    have hxi : (j:ℝ)^2/((m:ℝ)+1) ≤ (u-a)*x := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hr) (sq_nonneg _)).trans
        (by rw [mul_comm];exact mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr au.le))
    have hc : relative F n*Real.exp (u*x) ≤ (C*D)*Real.exp ((u-a)*x) := by
      calc _ ≤ relative F n*(term x (j^2)*D) := mul_le_mul_of_nonneg_left hK (relativePos _ _)
        _ = (relative F n*term x (j^2))*D := by ring
        _ ≤ (C*Real.exp ((j:ℝ)^2/((m:ℝ)+1)))*D := mul_le_mul_of_nonneg_right hJ hD
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hxi) (mul_nonneg hC hD)
          linarith only [hh,show C*Real.exp ((j:ℝ)^2/((m:ℝ)+1))*D=(C*D)*Real.exp ((j:ℝ)^2/((m:ℝ)+1)) by ring]
    apply le_of_mul_le_mul_right _ (Real.exp_pos ((u-a)*x))
    change relative F n*Real.exp (a*x)*Real.exp ((u-a)*x) ≤ _
    rw [mul_assoc,←Real.exp_add,show a*x+(u-a)*x=u*x by ring]
    exact hc
