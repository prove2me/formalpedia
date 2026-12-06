-- Prove2me | solution 2 for GlobalTheory.SatInd.cosetT_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:27.253927+00:00
-- url     : https://prove2.me/submissions/fb572eb7-0af0-4290-8320-e3a747f313af

import Mathlib
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_eb.hex_33.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeC
import Definitions.hex_66.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIff
import Theorems.hex_0f.hex_3a.Thm_GlobalTheory_SatInd_cosetT_v_image
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd Formalism.UG.P
open GlobalTheory GlobalTheory.SatInd
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SatInd
theorem _root_.solution (g : K ≃+* K) (hint : ∀ x, x ∈ intL K ↔ g x ∈ intL K) {ϖ ϖ' : K}
    (hv : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (hv' : Valued.v ϖ' = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    Valued.v (g ϖ * ϖ'⁻¹) = 1 := by
  have hint' : ∀ x, x ∈ intL K ↔ g.symm x ∈ intL K := by
    intro x; rw [hint (g.symm x), RingEquiv.apply_symm_apply]
  have hmem : ∀ x : K, x ∈ intL K ↔ Valued.v x ≤ 1 := fun x => Iff.rfl
  have hϖ0 : ϖ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hv; exact absurd hv WithZero.zero_ne_coe
  have hinv : Valued.v ϖ⁻¹ = ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [map_inv₀, hv, ← WithZero.coe_inv]; rfl
  have hinv' : Valued.v ϖ'⁻¹ = ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [map_inv₀, hv', ← WithZero.coe_inv]; rfl
  have hone : ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) *
      ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = 1 := by
    rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
  have h1 : Valued.v (g ϖ * ϖ'⁻¹) ≤ 1 := by
    rw [Valuation.map_mul, hinv', ← hone]
    exact mul_le_mul' (cosetT_v_image g hint hv) le_rfl
  have h2 : Valued.v (g.symm ϖ' * ϖ⁻¹) ≤ 1 := by
    rw [Valuation.map_mul, hinv, ← hone]
    exact mul_le_mul' (cosetT_v_image g.symm hint' hv') le_rfl
  have h3 : Valued.v (g ϖ * ϖ'⁻¹)⁻¹ ≤ 1 := by
    have e : (g ϖ * ϖ'⁻¹)⁻¹ = g (g.symm ϖ' * ϖ⁻¹) := by
      rw [map_mul, RingEquiv.apply_symm_apply, map_inv₀, mul_inv, inv_inv, mul_comm]
    rw [e, ← hmem, ← hint, hmem]; exact h2
  rw [map_inv₀] at h3
  have hϖ'0 : ϖ' ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hv'; exact absurd hv' WithZero.zero_ne_coe
  have hne : Valued.v (g ϖ * ϖ'⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero ((map_ne_zero g).2 hϖ0) (inv_ne_zero hϖ'0))
  exact le_antisymm h1 (by
    have := mul_le_mul' (le_refl (Valued.v (g ϖ * ϖ'⁻¹))) h3
    rwa [mul_inv_cancel₀ hne, mul_one] at this)
end GlobalTheory.SatInd
