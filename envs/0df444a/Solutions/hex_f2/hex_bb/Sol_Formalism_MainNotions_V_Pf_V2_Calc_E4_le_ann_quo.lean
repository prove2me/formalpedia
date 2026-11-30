-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.le_ann_quo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:11.34022+00:00
-- url     : https://prove2.me/submissions/0af8272d-e362-4025-99d5-429ce5f47d95

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
variable [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution (𝔮 : Ideal R) : 𝔮 ≤ ((GMod.self 𝒜).quo 𝔮).Ann := by
  intro a ha
  refine Module.mem_annihilator.mpr fun x => ?_
  have hx : ∀ x : R ⧸ (𝔮 : Submodule R R), a • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact 𝔮.mul_mem_right y ha
  exact hx x
end Formalism.MainNotions.V.Pf.V2.Calc.E4
