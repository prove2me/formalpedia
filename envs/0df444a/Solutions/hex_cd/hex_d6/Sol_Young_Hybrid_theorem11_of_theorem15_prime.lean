-- Prove2me | solution 1 for Young.Hybrid.theorem11_of_theorem15_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T18:26:45.915225+00:00
-- url     : https://prove2.me/submissions/1ec21362-e1dc-45dc-a4a3-e944f4a8b794

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_c1.hex_04.Def_Young_Hybrid_Thm16Final
import Definitions.hex_1a.hex_1c.Def_Young_Hybrid_Thm16Smooth
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_5f.hex_66.Thm_Young_Hybrid_h1_all_of_prim
import Theorems.hex_0b.hex_f8.Thm_Young_Hybrid_h1_caseI_prime_prime
import Theorems.hex_09.hex_a3.Thm_Young_Hybrid_h1_of_caseI
import Theorems.hex_d7.hex_e4.Thm_Young_Hybrid_h2_all_of_prim
import Theorems.hex_2d.hex_f4.Thm_Young_Hybrid_h2_of_h1
import Theorems.hex_f1.hex_d9.Thm_Young_Hybrid_theorem11_of_props
import Theorems.hex_bc.hex_09.Thm_Young_Hybrid_theorem16_prime_prime_prim
import Mathlib

/-!
# Young's Theorem 1.6, assembled

* `Theorem16''`: Theorem 1.6 in the range `N ≤ Q²kT`, with the `ε`-window of `\bar{Δ'}` taken
  as `W = (QkTN)^ε` (`DeltaPrimeWin`). Young's proof inflates `R` and `U` by `(QkTN)^{O(ε)}`,
  which this window absorbs; the window `(Q₀²kTN)^ε` of `Theorem16'` (with `Q₀ = N/(kQT)`) can
  be smaller than `1` and then says nothing.
* `theorem16''_prim`: **Theorem 1.6 for primitive `θ`**, from the smooth bound
  `exists_smooth_core`, with the edge cases (small `QkTN`, `Y > Q/4`, `T < 2`) done separately.
* `h1_caseI''`, `theorem11_of_prim''`: the bootstrap with `Theorem16''`, so Theorem 1.1 follows
  from Theorem 1.5 (`Theorem15' primΘ`) alone: `theorem11_of_theorem15'`.
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

















/-! ### Theorem 1.6 -/



/-! ### The bootstrap with `Theorem16''` -/



/-- **Young's Proposition 2.6** from `Theorem16''`. -/
theorem h1_of_h2'' (T16 : Theorem16'' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    H1 Θ (2 - 1 / e) :=
  h1_of_caseI he1 he2 (h1_caseI_prime_prime T16 he1 he2 h)

/-- The bootstrap for a sub-family `Θ` (`theorem11_of_theta`), with `Theorem16''`. -/
theorem theorem11_of_theta'' (T15 : Theorem15' Θ) (T16 : Theorem16'' Θ)
    (tr1 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H1 Θ e → H1 allΘ e)
    (tr2 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H2 Θ e → H2 allΘ e) : Theorem11 := by
  have hr : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → 1 ≤ 2 - 1 / e ∧ 2 - 1 / e ≤ 2 := fun e he1 _ ↦ by
    have h0 : 0 < 1 / e := by positivity
    have h1 : 1 / e ≤ 1 := by rw [div_le_one (by linarith)]; exact he1
    constructor <;> linarith
  exact theorem11_of_props
    (fun e he1 he2 h ↦ tr2 _ (hr e he1 he2).1 (hr e he1 he2).2 (h2_of_h1 T15 he1 he2 h))
    (fun e he1 he2 h ↦ tr1 _ (hr e he1 he2).1 (hr e he1 he2).2 (h1_of_h2'' T16 he1 he2 h))

/-- Theorem 1.1 from Theorems 1.5 and 1.6 for primitive `θ`. -/
theorem theorem11_of_prim'' (T15 : Theorem15' primΘ) (T16 : Theorem16'' primΘ) : Theorem11 :=
  theorem11_of_theta'' T15 T16 (fun _ he1 _ h ↦ h1_all_of_prim he1 h)
    (fun _ he1 _ h ↦ h2_all_of_prim he1 h)



end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Young's Theorem 1.1 from Theorem 1.5 alone**: Theorem 1.6 is `theorem16''_prim`. -/
theorem solution (T15 : Theorem15' primΘ) : Theorem11 :=
  theorem11_of_prim'' T15 theorem16_prime_prime_prim
