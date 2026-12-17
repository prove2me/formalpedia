-- Prove2me | solution 1 for Young.Hybrid.bilForm_mainPair
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:45:42.629495+00:00
-- url     : https://prove2.me/submissions/d82e634f-52ff-4b85-9ca0-8edeff585084

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_8d.hex_5f.Def_Young_Hybrid_E1Fam
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_65.hex_86.Def_Young_Hybrid_SElem
import Definitions.hex_55.hex_fd.Def_Young_Hybrid_STrunc
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2c.hex_b4.Def_Young_Hybrid_Tail
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_15.hex_aa.Thm_Young_Hybrid_bilForm_base_prime
import Theorems.hex_29.hex_c7.Thm_Young_Hybrid_continuous_lamC
import Theorems.hex_a9.hex_cd.Thm_Young_Hybrid_pairCoef_eq_pcoef
import Theorems.hex_bd.hex_05.Thm_Young_Hybrid_pcoef_eq_lamF
import Mathlib

/-!
# The truncated part `S_{≤Y}` and the main terms (Theorem 1.5, stage E2)

For a family `x ∈ Fm` with side values `Φ_x` (completely multiplicative, `|Φ_x(g)|² = 1[(g, q_x k) = 1]`)
and coefficients `β_x`, put `c_x(p) = ∫ β_x(t) λ_{Φ_x, t}(p) dt` and `A(p) = Σ_x c_x(p)`.

* `sTrunc_eq`: the `g`-sum of `S_{≤Y}` at `(a, b)` is the sum in `elem_side`,
  `Σ_g w(g²/(N/ab)) |Σ_{x, (g, q_x k) = 1} c_x(a, b)|²`.
* `bilForm_mainPair`: the bilinear form with kernel `mainPair` (the polar terms of the dual side,
  `pairKernel_split'`) is the main term of `elem_side`.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι : Type*}











theorem mainPair_eq {M : ℕ} {ξ : DirichletCharacter ℂ M} {Φ₁ Φ₂ : ℕ → ℂ}
    (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (t₁ t₂ N Y : ℝ) :
    mainPair ξ (t₂ - t₁) N Y =
      ∑ c ∈ copLe Y, mainW M N c * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c) := by
  unfold mainPair
  refine sum_congr rfl fun c _ ↦ ?_
  rw [pairCoef_eq_pcoef, pcoef_eq_lamF hξ t₁ t₂ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)]
  unfold mainW lamC
  ring











end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι : Type*}

theorem solution (Fm : Finset ι) {β : ι → ℝ → ℂ} (hβ : BetaOK β) (Φ : ι → ℕ → ℂ)
    (M : ι → ι → ℕ) (ξ : (x₁ x₂ : ι) → DirichletCharacter ℂ (M x₁ x₂))
    (hξ : ∀ x₁ x₂ (n : ℕ), ξ x₁ x₂ n = conj (Φ x₁ n) * Φ x₂ n) (N Y : ℝ) :
    bilForm Fm Fm (fun x₁ t₁ x₂ t₂ ↦ mainPair (ξ x₁ x₂) (t₂ - t₁) N Y) β β =
      ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm, ∑ c ∈ copLe Y, mainW (M x₁ x₂) N c *
        (conj (sideC β Φ x₁ (c.1.1 + 1, c.1.2 + 1)) * sideC β Φ x₂ (c.1.1 + 1, c.1.2 + 1)) := by
  have e : (fun x₁ t₁ x₂ t₂ ↦ mainPair (ξ x₁ x₂) (t₂ - t₁) N Y) = fun x₁ t₁ x₂ t₂ ↦
      ∑ c ∈ copLe Y, mainW (M x₁ x₂) N c * (conj (lamC (Φ x₁) t₁ c) * lamC (Φ x₂) t₂ c) := by
    funext x₁ t₁ x₂ t₂
    exact mainPair_eq (hξ x₁ x₂) t₁ t₂ N Y
  rw [e, bilForm_base_prime (copLe Y) (fun x₁ x₂ c ↦ mainW (M x₁ x₂) N c)
    (fun x c ↦ continuous_lamC (Φ x) c) (fun x c ↦ continuous_lamC (Φ x) c) hβ hβ]
  rfl
