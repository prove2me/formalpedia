-- Prove2me | solution 1 for Young.Hybrid.norm_family_W_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:56.594673+00:00
-- url     : https://prove2.me/submissions/97854f36-d7cc-4cb0-b281-c176c56120a2

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_6a.hex_9f.Thm_Young_Hybrid_continuous_orthG
import Theorems.hex_43.hex_c0.Thm_Young_Hybrid_norm_orth_W_le
import Theorems.hex_1e.hex_e5.Thm_Young_Hybrid_sum_orthG_twist
import Mathlib

/-!
# The bilinear family bound for a general weight (blueprint, Prop. 5.5 Step 8)

`norm_family_le` handles the weight `w(|t|/T)`. In the shifted part of `S_∞` the separation
variable `τ` moves the weight to `w(|t − τ|/T)`, so here the weight is any continuous, compactly
supported `W ≥ 0`, with `Ŵ(L) = ∫ W(t) e^{itL} dt`. The bound is
`φ(ℓ) |Σ_χ κ_c Σ_{u,v} 1[orth] A_uχ \bar{A'_vχ} Ŵ(L(u, v))| ≤ K ∫ W(t) G(t) dt` with
`G = ½ (famG A + famG A')` (`norm_family_W_le`). The `τ`-average of the right side is then
estimated block by block (`ShiftT`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid













end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The bilinear family bound for a general weight**: for `|κ_c| ≤ K`,
`φ(ℓ) |Σ_{x ∈ primFam R ℓ} κ_c Σ_{u,v} 1[orth] A_uχ \bar{A'_vχ} Ŵ(L)| ≤
K ∫ W(t) ½ (famG A (t) + famG A' (t)) dt`. -/
theorem solution {W : ℝ → ℝ} (hW : Continuous W) (hWs : HasCompactSupport W)
    (hW0 : ∀ t, 0 ≤ W t) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (R N : ℝ) (κ : ℕ → ℂ) {K : ℝ}
    (hκ : ∀ c, ‖κ c‖ ≤ K) (A A' : ℕ × ℕ → ℂ) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHatW W (logRatio u v)
        else 0‖ ≤
      K * ∫ t, W t * ((famG allΘ R ℓ N A t + famG allΘ R ℓ N A' t) / 2) := by
  have : NeZero ℓ := ⟨by omega⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0)
  have hφ : (0 : ℝ) ≤ ℓ.totient := Nat.cast_nonneg _
  have hc : ∀ x : Σ j : ℕ, DirichletCharacter ℂ j, Continuous fun t ↦
      W t * ((orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2) := fun x ↦
    hW.mul (((continuous_orthG _ _ _).add (continuous_orthG _ _ _)).div_const 2)
  have hsum : ∫ t, W t * ((famG allΘ R ℓ N A t + famG allΘ R ℓ N A' t) / 2) =
      ∑ x ∈ primFam R ℓ,
        ∫ t, W t * ((orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2) := by
    rw [← integral_finsetSum _ fun x _ ↦ (hc x).integrable_of_hasCompactSupport hWs.mul_right]
    congr 1; ext t
    rw [← mul_sum, ← sum_div, sum_add_distrib, sum_orthG_twist, sum_orthG_twist]
  rw [hsum, mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [norm_mul]
  calc (ℓ.totient : ℝ) * (‖κ x.1‖ * ‖∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHatW W (logRatio u v)
        else 0‖)
      = ‖κ x.1‖ * ((ℓ.totient : ℝ) * ‖∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHatW W (logRatio u v)
        else 0‖) := by ring
    _ ≤ K * ∫ t, W t * ((orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2) :=
        mul_le_mul (hκ _) (norm_orth_W_le hW hWs hW0 N _ _) (by positivity) hK
