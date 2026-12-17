-- Prove2me | solution 1 for Young.Hybrid.continuous_dualFac0_joint
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:43.526307+00:00
-- url     : https://prove2.me/submissions/ed64338b-f151-4e7f-9cf1-0a396efdcb76

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_62.hex_d5.Thm_Young_Hybrid_LFunctionTrivChar_line_ne_one
import Theorems.hex_eb.hex_cd.Thm_Young_Hybrid_continuous_lineS
import Theorems.hex_a8.hex_b5.Thm_Young_Hybrid_eulerFac_ne_zero
import Theorems.hex_ad.hex_aa.Thm_Young_Hybrid_hasDerivAt_GammaR
import Mathlib

/-!
# The dual factor on the line `Re s = 1 - ε` (Theorem 1.5, stage E2)

On `s = 1 - ε + iy` the numerator-free dual factor `D₀(s)` is jointly continuous in `(y, u)`
(`continuous_dualFac0_joint`) and bounded uniformly in `u` by `C N^{1-ε} q^{2ε-1} (1 + |y|)^3`
(`norm_dualFac0_one_sub_le`).
-/

open Complex MeasureTheory

namespace Young.Hybrid









theorem continuous_Gammaℝ_right {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hre : ∀ p, 0 < (f p).re) :
    Continuous fun p ↦ Complex.Gammaℝ (f p) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (differentiableAt_Gammaℝ_of_re_pos (hre p)).continuousAt.comp hf.continuousAt
where
  differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s :=
    (hasDerivAt_GammaR hs).differentiableAt

theorem continuous_gammaFac_joint {ε : ℝ} (hε : 0 < ε) :
    Continuous fun p : ℝ × ℝ ↦ gammaFac (1 - lineS ε p.1) p.2 := by
  unfold gammaFac
  simp only [div_eq_mul_inv, mul_inv]
  have hi : ∀ f : ℝ × ℝ → ℂ, Continuous f → Continuous fun p ↦ (Complex.Gammaℝ (f p))⁻¹ :=
    fun f hf ↦ Complex.differentiable_Gammaℝ_inv.continuous.comp hf
  have hl := continuous_lineS ε
  refine ((continuous_Gammaℝ_right ?_ ?_).mul (continuous_Gammaℝ_right ?_ ?_)).mul
    ((hi _ ?_).mul (hi _ ?_))
  · exact (continuous_const.sub (hl.comp continuous_fst)).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · intro p; simp [lineS]; linarith
  · exact (continuous_const.sub (hl.comp continuous_fst)).sub
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · intro p; simp [lineS]; linarith
  · exact (continuous_const.sub (continuous_const.sub (hl.comp continuous_fst))).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · exact (continuous_const.sub (continuous_const.sub (hl.comp continuous_fst))).sub
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)

theorem continuous_H0_joint {q : ℕ} (M : ℕ) (ξ : DirichletCharacter ℂ q) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun p : ℝ × ℝ ↦ H0 M ξ p.2 (lineS ε p.1) := by
  unfold H0
  have hl := continuous_lineS ε
  have c : ∀ (χ : DirichletCharacter ℂ q) (f : ℝ × ℝ → ℂ), Continuous f →
      Continuous fun p ↦ eulerFac M χ (f p) := by
    intro χ f hf
    unfold eulerFac
    refine continuous_finsetProd _ fun p hp ↦ continuous_const.sub (continuous_const.mul ?_)
    exact hf.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero))
  refine Continuous.inv₀ ((c ξ _ ?_).mul (c ξ⁻¹ _ ?_)) fun p ↦ mul_ne_zero ?_ ?_
  · exact (continuous_const.sub (hl.comp continuous_fst)).sub
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · exact (continuous_const.sub (hl.comp continuous_fst)).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · exact eulerFac_ne_zero M ξ (by simp [lineS]; linarith)
  · exact eulerFac_ne_zero M ξ⁻¹ (by simp [lineS]; linarith)



theorem continuous_L0_line (M : ℕ) [NeZero M] {ε : ℝ} (hε2 : ε < 1 / 2) :
    Continuous fun y : ℝ ↦ DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ((DirichletCharacter.differentiableAt_LFunction _ _
    (Or.inl (LFunctionTrivChar_line_ne_one hε2 y))).continuousAt).comp
      (f := fun y : ℝ ↦ 2 * (1 - lineS ε y)) (by unfold lineS; fun_prop)





end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- **Joint continuity of `D₀` on the line `Re s = 1 - ε`.** -/
theorem solution {q M : ℕ} [NeZero q] [NeZero M] (ξ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Continuous fun p : ℝ × ℝ ↦ dualFac0 q M ξ p.2 N (lineS ε p.1) := by
  have e : ∀ p : ℝ × ℝ, dualFac0 q M ξ p.2 N (lineS ε p.1) =
      (N : ℂ) ^ lineS ε p.1 * ((q : ℂ) ^ (1 - 2 * lineS ε p.1) * gammaFac (1 - lineS ε p.1) p.2) *
        DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε p.1)) * H0 M ξ p.2 (lineS ε p.1) := by
    intro p; unfold dualFac0 H0; rw [div_eq_mul_inv]
  simp only [e]
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hl := (continuous_lineS ε).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  refine (((hl.const_cpow (Or.inl hN0)).mul
    (((continuous_const.sub (continuous_const.mul hl)).const_cpow (Or.inl hq0)).mul
      (continuous_gammaFac_joint hε))).mul
    ((continuous_L0_line M hε2).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)))).mul (continuous_H0_joint M ξ hε)
