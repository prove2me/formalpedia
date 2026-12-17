-- Prove2me | solution 1 for Young.Hybrid.lfun_pair_gcd
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:27.757013+00:00
-- url     : https://prove2.me/submissions/c4c770cd-b426-43e6-96bc-0a5c9bc38f98

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_4d.hex_3b.Thm_Young_Hybrid_natMul_cpow
import Theorems.hex_38.hex_6e.Thm_Young_Hybrid_norm_copInd_le
import Theorems.hex_04.hex_88.Thm_Young_Hybrid_pairCoef_gcdEquiv
import Theorems.hex_0f.hex_4a.Thm_Young_Hybrid_summable_norm_pairCoef_cop
import Theorems.hex_07.hex_fc.Thm_Young_Hybrid_tsum_copInd
import Theorems.hex_7c.hex_ca.Thm_Young_Hybrid_tsum_pairCoef
import Mathlib

/-!
# Factoring out the gcd in the dual sum (Theorem 1.5, stage E)

Writing `(m, n) = (g a, g b)` with `gcd(a, b) = 1`,
`L(w - iu, χ) L(w + iu, χ⁻¹) = L(2w, χ₀) Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (ab)^{-w}`,
since `χ(g) \bar χ(g) = 1_{(g, M) = 1}`. The pole of `L(2w, χ₀)` at `w = 1/2` produces the
dual polar term that matches the elementary main term.
-/

open Complex

namespace Young.Hybrid





















theorem summable_norm_copInd_sq (M : ℕ) {w : ℂ} (hw : 1 < w.re) :
    Summable fun g : ℕ ↦ ‖copInd M g * (((g + 1) * (g + 1) : ℕ) : ℂ) ^ (-w)‖ := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-w.re) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  refine hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun g ↦ ?_
  rw [norm_mul, natMul_cpow, norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos g), neg_re]
  have h1 : (((g + 1 : ℕ) : ℝ)) ^ (-w.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos g) (by linarith)
  calc ‖copInd M g‖ * ((((g + 1 : ℕ) : ℝ)) ^ (-w.re) * (((g + 1 : ℕ) : ℝ)) ^ (-w.re))
      ≤ 1 * (1 * (((g + 1 : ℕ) : ℝ)) ^ (-w.re)) := by
        gcongr
        · exact norm_copInd_le M g
    _ = _ := by ring



/-- **Factoring out the gcd.** -/
theorem tsum_pairCoef_gcd {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    ∑' i : ℕ × ℕ, pairCoef χ u i * (((i.1 + 1) * (i.2 + 1) : ℕ) : ℂ) ^ (-w) =
      (∑' g : ℕ, copInd M g * (((g + 1) * (g + 1) : ℕ) : ℂ) ^ (-w)) *
        ∑' c : CopPair, pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w) := by
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_copInd_sq M hw)
    (summable_norm_pairCoef_cop χ u hw)]
  rw [← gcdEquiv.tsum_eq (fun i : ℕ × ℕ ↦ pairCoef χ u i * (((i.1 + 1) * (i.2 + 1) : ℕ) : ℂ) ^ (-w))]
  exact tsum_congr fun p ↦ pairCoef_gcdEquiv χ u w p.1 p.2



end Young.Hybrid



open Complex
open Young
open Young.Hybrid

/-- **The L-function form**: `L(w - iu, χ) L(w + iu, χ⁻¹) = L(2w, χ₀) Σ_{(a,b)=1} ...`. -/
theorem solution {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    χ.LFunction (w - (u : ℂ) * I) * χ⁻¹.LFunction (w + (u : ℂ) * I) =
      DirichletCharacter.LFunctionTrivChar M (2 * w) *
        ∑' c : CopPair, pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w) := by
  rw [← tsum_pairCoef χ u hw, ← tsum_copInd M (w := w) (by linarith)]
  have e1 : ∀ i : ℕ × ℕ, (((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) : ℝ)) : ℂ) =
      (((i.1 + 1) * (i.2 + 1) : ℕ) : ℂ) := fun i ↦ by push_cast; ring
  have e2 : ∀ g : ℕ, ((((g + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) = (((g + 1) * (g + 1) : ℕ) : ℂ) :=
    fun g ↦ by push_cast; ring
  simp only [e1, e2]
  exact tsum_pairCoef_gcd χ u hw
