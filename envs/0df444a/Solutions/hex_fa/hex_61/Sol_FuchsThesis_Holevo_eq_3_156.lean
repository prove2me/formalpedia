-- Prove2me | solution 1 for FuchsThesis.Holevo.eq_3_156
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:44:35.352297+00:00
-- url     : https://prove2.me/submissions/792699dc-fb5e-4829-906d-6fad24d18bba

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_1b.hex_53.Def_FuchsVdGraaf_outcomeDist
import Definitions.hex_8d.hex_bc.Def_FuchsThesis_Holevo_mixState
import Definitions.hex_2d.hex_95.Def_FuchsThesis_Holevo_mutualInfo

open Matrix FuchsVdGraaf FuchsThesis.Holevo Filter
open scoped MatrixOrder ComplexOrder Topology

private lemma outcome_nonneg {d : Type} [Fintype d] [DecidableEq d]
    {A X : Matrix d d ℂ} (hA : A.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (A * X).trace.re := by
  let S := CFC.sqrt X
  have hS := (CFC.sqrt_nonneg X).posSemidef.isHermitian
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self _ hX.nonneg
  have hsand : (S * A * S).PosSemidef := by
    simpa only [S, hS.eq] using hA.conjTranspose_mul_mul_same S
  have ht : (S * A * S).trace = (A * X).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm S, Matrix.mul_assoc, hSS]
  exact (Complex.nonneg_iff.mp (ht ▸ hsand.trace_nonneg)).1

private lemma entropy_term_derivs (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let p := fun s : ℝ => (1 - s) * a + s * b
    let g := fun s : ℝ => (-Real.log (p s) - 1) * (b - a)
    HasDerivAt (fun s => Real.negMulLog (p s)) (g t) t ∧
    HasDerivAt g (-(b - a) ^ 2 / p t) t := by
  dsimp only
  let p := fun s : ℝ => (1 - s) * a + s * b
  have hp : HasDerivAt p (b - a) t := by
    have hh := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a).add
      ((hasDerivAt_id t).mul_const b)
    change HasDerivAt (fun s : ℝ => (1-s)*a+s*b) ((0-1)*a + 1*b) t at hh
    simpa [p, sub_eq_add_neg, add_comm] using hh
  by_cases hz : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp [Real.negMulLog_zero, hasDerivAt_const]
  · have hpos : 0 < p t := by
      rcases lt_or_eq_of_le ha with ha' | ha'
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) ha') (mul_nonneg ht.1.le hb)
      · have hb' : 0 < b := lt_of_le_of_ne hb (fun h => hz ⟨ha'.symm, h.symm⟩)
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) ha) (mul_pos ht.1 hb')
    refine ⟨(Real.hasDerivAt_negMulLog hpos.ne').comp t hp, ?_⟩
    have hd := (((hp.log hpos.ne').neg.sub_const 1).mul_const (b-a))
    have hc : -(b-a) ^ 2 / p t = -((b-a) / p t) * (b-a) := by ring
    rw [hc]
    exact hd

theorem solution {d : Type} [Fintype d] [DecidableEq d] (ρ0 ρ1 : Matrix d d ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1)
    {m : ℕ} (E : Fin m → Matrix d d ℂ) (hE : FuchsVdGraaf.IsPOVM E) (t : ℝ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun s => mutualInfo ρ0 ρ1 E s) t ∧
      HasDerivAt (deriv (fun s => mutualInfo ρ0 ρ1 E s))
        (-∑ b, (Matrix.trace ((ρ1 - ρ0) * E b)).re ^ 2 /
          FuchsVdGraaf.outcomeDist (mixState ρ0 ρ1 t) E b)
        t := by
  classical
  let p₀ := outcomeDist ρ0 E
  let p₁ := outcomeDist ρ1 E
  let p := fun (s : ℝ) (b : Fin m) => (1 - s) * p₀ b + s * p₁ b
  have hmix (s : ℝ) (b : Fin m) : outcomeDist (mixState ρ0 ρ1 s) E b = p s b := by
    simp only [outcomeDist, mixState, add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, p, p₀, p₁]
  have hdelta (b : Fin m) : ((ρ1 - ρ0) * E b).trace.re = p₁ b - p₀ b := by
    simp [p₀, p₁, outcomeDist, sub_mul]
  let g := fun (s : ℝ) (b : Fin m) => (-Real.log (p s b) - 1) * (p₁ b - p₀ b)
  have hterm (b : Fin m) (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun y => Real.negMulLog (p y b)) (g s b) s ∧
      HasDerivAt (fun y => g y b) (-(p₁ b - p₀ b) ^ 2 / p s b) s :=
    entropy_term_derivs _ _ s (outcome_nonneg h0.1 (hE.1 b)) (outcome_nonneg h1.1 (hE.1 b)) hs
  let G := fun s => (∑ b, g s b) + shannonNat p₀ - shannonNat p₁
  have hfirst (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun y => mutualInfo ρ0 ρ1 E y) (G s) s := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => (hterm b s hs).1)
    have hL := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (shannonNat p₀)
    have hR := (hasDerivAt_id s).mul_const (shannonNat p₁)
    have hsum := (hh.sub hL).sub hR
    change HasDerivAt (fun y : ℝ => (∑ b, Real.negMulLog (p y b)) -
      (1-y) * shannonNat p₀ - y * shannonNat p₁)
      ((∑ b, g s b) - (0-1) * shannonNat p₀ - 1 * shannonNat p₁) s at hsum
    simpa [G, mutualInfo, shannonNat, hmix, p₀, p₁] using hsum
  refine ⟨(hfirst t ht).differentiableAt, ?_⟩
  have hG := ((HasDerivAt.fun_sum (u := Finset.univ)
    (fun b _ => (hterm b t ht).2)).add_const (shannonNat p₀)).sub_const (shannonNat p₁)
  have hlocal : deriv (fun y => mutualInfo ρ0 ρ1 E y) =ᶠ[𝓝 t] G := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with s hs
    exact (hfirst s hs).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ hlocal
  simpa only [G, hmix, hdelta, ← Finset.sum_neg_distrib, neg_div] using hG
