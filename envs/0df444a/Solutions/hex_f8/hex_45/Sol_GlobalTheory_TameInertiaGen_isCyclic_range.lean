-- Prove2me | solution 1 for GlobalTheory.TameInertiaGen.isCyclic_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:12:21.741448+00:00
-- url     : https://prove2.me/submissions/3c20925f-cf06-4bee-945f-93df98704a24

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.TameInertiaGen
theorem _root_.solution (A : ValuationSubring Ω) {r : Ωˣ} {N p : ℕ} (hN : N ≠ 0) (hr : (r : Ω) ^ N = p) :
    IsCyclic (tameChar (E := E) A hN hr).range := by
  have : NeZero N := ⟨hN⟩
  have : IsCyclic ((rootsOfUnity N Ω).map (QuotientGroup.mk' A.principalUnitGroup)) :=
    isCyclic_of_surjective _ ((QuotientGroup.mk' A.principalUnitGroup).subgroupMap_surjective _)
  refine Subgroup.isCyclic_of_le (H' := (rootsOfUnity N Ω).map (QuotientGroup.mk' A.principalUnitGroup)) ?_
  rintro _ ⟨σ, rfl⟩
  exact ⟨cob σ.1 r, cob_pow_eq_one σ.1 hr, rfl⟩
end GlobalTheory.TameInertiaGen
