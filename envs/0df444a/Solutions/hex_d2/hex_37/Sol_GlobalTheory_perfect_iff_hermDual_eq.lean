-- Prove2me | solution 1 for GlobalTheory.perfect_iff_hermDual_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:25:22.978856+00:00
-- url     : https://prove2.me/submissions/f2d75341-8ce4-4e14-8c80-df54dffbf3a5

import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Theorems.hex_c0.hex_78.Thm_GlobalTheory_coe_different_ne_zero
import Theorems.hex_ca.hex_82.Thm_GlobalTheory_fractionalIdeal_inv_smul_smul
import Theorems.hex_09.hex_2a.Thm_GlobalTheory_traceFormDual_eq
import Theorems.hex_50.hex_62.Thm_GlobalTheory_hermDual_eq_smul_traceFormDual
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_perfect_iff_traceFormDual_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing
open scoped nonZeroDivisors
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {G : Matrix (Fin r) (Fin r) E} {Λ Λ₁ Λ₂ : Submodule (𝓞 E) (Fin r → E)}
namespace GlobalTheory
theorem _root_.solution {ξ : E} (hξ : ξ ≠ 0) (hG : G.det ≠ 0)
    (hΛ : ReciprocityTheory.MultiplicativeHeights.IsLattice Λ) :
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, EFf ξ G x y = k) ∧
      ∀ φ : Λ →+ ℤ, ∃ x ∈ Λ, ∀ y : Λ, (φ y : ℚ) = EFf ξ G x y) ↔
    hermDual G Λ =
      ((FractionalIdeal.spanSingleton (𝓞 E)⁰ ξ *
        (differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) :
          Submodule (𝓞 E) E) • Λ := by
  rw [perfect_iff_traceFormDual_eq hξ hG hΛ]
  constructor
  · intro h
    rw [hermDual_eq_smul_traceFormDual hξ, h]
  · intro h
    rw [traceFormDual_eq hξ, h, fractionalIdeal_inv_smul_smul
      (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hξ) coe_different_ne_zero)]
end GlobalTheory
