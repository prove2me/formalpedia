-- Prove2me | Theorems.hex_02.hex_0b.Thm_UpperTheory_V_FW_sgnStab
-- name    : UpperTheory.V.FW.sgnStab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:27:51.612052+00:00
-- url     : https://prove2.me/theorems/020bcf39-c59a-5433-b6a4-17bf34436fbd
-- title:
--   FW: sgn Stab
-- statement:
--   The FW construction uses the sgn Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/SgnStab.lean#L12-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/SgnStab.lean#L12-L51

import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
import Definitions.hex_27.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_ConjEq
import Definitions.hex_a7.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_SgnStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.FW
open scoped nonZeroDivisors

theorem UpperTheory.V.FW.sgnStab :
    ∀ (M : ℕ) [NeZero M] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L] [IsCMField L] (φ : L →+* ℂ), Function.Surjective (embT M L φ) ∧ (∀ a : L, cE L a = a → sgn (embT M L φ) a ∈ evenF (-1 : (ZMod M)ˣ)) ∧ (∀ f ∈ sgnE (embT M L φ), ∀ g, (fun x => f (g * x)) ∈ sgnE (embT M L φ)) ∧ (fun _ => (1 : ZMod 2)) ∈ sgnE (embT M L φ) := by sorry
