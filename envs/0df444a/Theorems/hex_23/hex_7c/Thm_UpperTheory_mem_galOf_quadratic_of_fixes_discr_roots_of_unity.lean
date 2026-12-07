-- Prove2me | Theorems.hex_23.hex_7c.Thm_UpperTheory_mem_galOf_quadratic_of_fixes_discr_roots_of_unity
-- name    : UpperTheory.mem_galOf_quadratic_of_fixes_discr_roots_of_unity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:29.099544+00:00
-- url     : https://prove2.me/theorems/237c8e68-427f-51e2-8cbb-1a7ef60fd3a3
-- title:
--   Upper Theory: mem gal Of quadratic of fixes discr roots of unity
-- statement:
--   The Upper Theory construction uses the mem gal Of quadratic of fixes discr roots of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MemGalOfQuadraticOfFixesDiscrRootsOfUnity.lean#L71-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MemGalOfQuadraticOfFixesDiscrRootsOfUnity.lean#L71-L117

import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_21.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_ExistsQuadraticGaussSum
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_fa.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MemGalOfQuadraticOfFixesDiscrRootsOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base

theorem UpperTheory.mem_galOf_quadratic_of_fixes_discr_roots_of_unity :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω], Module.finrank ℚ K = 2 → Odd (discr K).natAbs → ∀ g : G ℚ Ω, (∀ ζ : Ω, ζ ^ (discr K).natAbs = 1 → g ζ = ζ) → g ∈ galOf ℚ K Ω := by sorry
