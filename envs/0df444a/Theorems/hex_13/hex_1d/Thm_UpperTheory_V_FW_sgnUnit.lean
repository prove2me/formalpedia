-- Prove2me | Theorems.hex_13.hex_1d.Thm_UpperTheory_V_FW_sgnUnit
-- name    : UpperTheory.V.FW.sgnUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:45.603614+00:00
-- url     : https://prove2.me/theorems/131dba22-e9fa-4990-ac6e-f9619922c464
-- title:
--   FW: sgn Unit
-- statement:
--   The FW construction uses the sgn Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/SgnUnit.lean#L54-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/SgnUnit.lean#L54-L111

import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
import Definitions.hex_87.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_SinSign
import Definitions.hex_a9.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_SgnUnit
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

theorem UpperTheory.V.FW.sgnUnit :
    ∀ (M c : ℕ) [NeZero M] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L] [IsCMField L], c.Coprime M → Odd c → 2 < M → ∃ φ : L →+* ℂ, (fun t : (ZMod M)ˣ => ((c * (t : ZMod M).val / M : ℕ) : ZMod 2)) ∈ sgnE (embT M L φ) := by sorry
