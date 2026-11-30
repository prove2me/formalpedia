-- Prove2me | Theorems.hex_00.hex_cd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_lower_bound
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.lower_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:26:55.977164+00:00
-- url     : https://prove2.me/theorems/00cdaa26-11dc-5525-b6e7-6bdc3685de64
-- title:
--   Phi CMin: lower bound
-- statement:
--   The Phi CMin construction uses the lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinI.lean#L190-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinI.lean#L190-L270

import Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
import Mathlib
import Definitions.hex_47.hex_b9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts ComplexConjugate
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.lower_bound {cj : E → E} (hcj : ∀ (φ : E →+* ℂ) (z : E), φ (cj z) = star (φ z))
    (l : SymB cj Y →ₗ[ℝ] ℝ)
    (hpos : ∀ β : SymB cj Y, (∀ a, 0 ≤ (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a a) → β ≠ 0 → 0 < l β)
    {m : ℕ} (x x' : Fin m → Y)
    (htie : ∀ β : SymB cj Y, l β = ∑ i, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (x i) (x' i))
    (ν : Y →ₗ[ℤ] ℤ) (hν : ν ≠ 0) :
    (finrank ℚ E : ℝ) * ((((discr E).natAbs : ℝ) ^ 2)⁻¹) ^ ((1 : ℝ) / finrank ℚ E) ≤
      l (Pm hcj (Algebra.linearMap ℤ ℝ ∘ₗ ν) (Algebra.linearMap ℤ ℝ ∘ₗ ν)) := by sorry
