-- Prove2me | solution 2 for GlobalTheory.T.norm_galoisCharacter_padicAlgClosure_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:59:06.527652+00:00
-- url     : https://prove2.me/submissions/46802360-19d0-4afc-b34a-fa92a3cceb78

import Mathlib
import Definitions.hex_30.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisCharacterPadicAlgClosureEqOne
import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_4b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisCharacterPadicAlgClosureEqOneStatement
import Theorems.hex_17.hex_ee.Thm_GlobalTheory_ExpFrame_CharUnit_norm_char_eq_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ExpFrame Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N ReciprocityTheory.Gal Formalism.ConjugateSelfDual Polynomial
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (χ : G E Ω →* (PadicAlgCl l)ˣ), Continuous (GlobalTheory.TripleGal.rk1 χ) → ∀ g, ‖((χ g : (PadicAlgCl l)ˣ) : PadicAlgCl l)‖ = 1 := by
  first
  | exact GlobalTheory.ExpFrame.CharUnit.norm_char_eq_one
  | (intros; exact GlobalTheory.ExpFrame.CharUnit.norm_char_eq_one)
  | (apply GlobalTheory.ExpFrame.CharUnit.norm_char_eq_one <;> first | assumption | infer_instance)
