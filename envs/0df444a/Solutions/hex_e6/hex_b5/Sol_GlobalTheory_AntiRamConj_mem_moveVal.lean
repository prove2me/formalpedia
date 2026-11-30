-- Prove2me | solution 1 for GlobalTheory.AntiRamConj.mem_moveVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:24:16.5414+00:00
-- url     : https://prove2.me/submissions/2668948a-c049-4743-a2ce-631a38e42114

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiRamConj
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.AntiRamConj
theorem _root_.solution (c : Ω ≃+* Ω) (B : ValuationSubring Ω) (y : Ω) :
    y ∈ moveVal c B ↔ c.symm y ∈ B := Iff.rfl
end GlobalTheory.AntiRamConj
