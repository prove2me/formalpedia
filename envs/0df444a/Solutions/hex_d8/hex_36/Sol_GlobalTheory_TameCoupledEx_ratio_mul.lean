-- Prove2me | solution 1 for GlobalTheory.TameCoupledEx.ratio_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:40.559481+00:00
-- url     : https://prove2.me/submissions/852ab33f-55e9-4de9-b348-25aba568fc05

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_af.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubOneLtOfRed
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_TameCoupledEx_fix_rou
import Theorems.hex_b8.hex_ae.Thm_GlobalTheory_TameCoupledEx_ne_zero_of_pow_eq
import Theorems.hex_25.hex_29.Thm_Formalism_L2_NT_tameQuot_pow
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting
noncomputable section
open GlobalTheory GlobalTheory.TameCoupledEx
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable [CharZero Ω]
namespace GlobalTheory.TameCoupledEx
theorem _root_.solution {A : ValuationSubring Ω} {g : ℕ} (hgp : g.Prime) (hg : A.valuation ((g : ℕ) : Ω) < 1)
    {σ : G E Ω} (hσ : σ ∈ Ine (F := E) A) (τ : G E Ω) {N : ℕ} (hN : 0 < N) (hgN : ¬ g ∣ N) {y : Ω}
    (hy : y ^ N = ((g : ℕ) : Ω)) : (σ * τ) y / y = (σ y / y) * (τ y / y) := by
  have hg0 : ((g : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 hgp.ne_zero
  have hy0 := ne_zero_of_pow_eq hgp hN hy
  have hc : (τ y / y) ^ N = 1 := tameQuot_pow τ hg0 hy
  set c := τ y / y with hcdef
  have e : τ y = c * y := by rw [hcdef]; field_simp
  rw [AlgEquiv.mul_apply, e, map_mul, fix_rou hgp hg hσ hN hgN hc]
  field_simp
end GlobalTheory.TameCoupledEx
