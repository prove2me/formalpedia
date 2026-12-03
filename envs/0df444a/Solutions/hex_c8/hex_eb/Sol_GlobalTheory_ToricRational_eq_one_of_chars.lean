-- Prove2me | solution 1 for GlobalTheory.ToricRational.eq_one_of_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:55.618212+00:00
-- url     : https://prove2.me/submissions/7af2d77f-f134-42a8-a6e3-dbb392310e46

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
open GlobalTheory GlobalTheory.ToricRational
namespace GlobalTheory.ToricRational
theorem _root_.solution {Δ Ω : Type} [CommGroup Δ] [Finite Δ] [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {a : Δ}
    (h : ∀ r : Δ →* Ωˣ, r a = 1) : a = 1 := by
  haveI : NeZero ((Monoid.exponent Δ : ℕ) : Ω) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  by_contra ha
  obtain ⟨r, hr⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ Ω ha
  exact hr (h r)
end GlobalTheory.ToricRational
