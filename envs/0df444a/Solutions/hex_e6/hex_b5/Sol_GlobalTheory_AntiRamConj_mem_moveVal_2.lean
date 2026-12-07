-- Prove2me | solution 2 for GlobalTheory.AntiRamConj.mem_moveVal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:38.828336+00:00
-- url     : https://prove2.me/submissions/ceb24446-54f8-402e-a063-d5491af630fe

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
theorem solution (c : Ω ≃+* Ω) (B : ValuationSubring Ω) (y : Ω) :
    y ∈ moveVal c B ↔ c.symm y ∈ B := by 
  exact Iff.rfl
