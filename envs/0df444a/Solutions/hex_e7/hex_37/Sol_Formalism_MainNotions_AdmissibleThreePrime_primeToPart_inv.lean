-- Prove2me | solution 1 for Formalism.MainNotions.AdmissibleThreePrime.primeToPart_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:31:24.713386+00:00
-- url     : https://prove2.me/submissions/226275d1-1850-471f-abb2-70775d679197

import Mathlib
import Definitions.hex_7c.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AdmissibleThreePrime
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace Formalism.MainNotions.AdmissibleThreePrime
theorem _root_.solution {K : Type} [Field K] (ℓ : ℕ) (c : K) (hc : c ≠ 0) :
    Formalism.CyclotomicNorms.primeToPart ℓ c⁻¹ = (Formalism.CyclotomicNorms.primeToPart ℓ c)⁻¹ := by
  have ho : orderOf c⁻¹ = orderOf c := by
    let u : Kˣ := Units.mk0 c hc
    have h1 : (u : K) = c := rfl
    rw [← h1, ← Units.val_inv_eq_inv_val, orderOf_units, orderOf_units, orderOf_inv]
  unfold Formalism.CyclotomicNorms.primeToPart
  rw [ho, inv_pow]
end Formalism.MainNotions.AdmissibleThreePrime
