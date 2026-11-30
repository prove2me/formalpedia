-- Prove2me | Theorems.hex_36.hex_29.Thm_KStar_Ram_natAbs_discr_eq_finprod_conductor
-- name    : KStar.Ram.natAbs_discr_eq_finprod_conductor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:42:17.917545+00:00
-- url     : https://prove2.me/theorems/36297db7-fcb0-5821-ad17-029eb0654cfc
-- title:
--   Ram: nat Abs discr eq finprod conductor
-- statement:
--   The Ram construction uses the nat Abs discr eq finprod conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CondDisc.lean#L88-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/CondDisc.lean#L88-L124

import Definitions.hex_82.hex_61.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CycDifferent
import Definitions.hex_19.hex_d3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_RootNorm
import Definitions.hex_da.hex_cb.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Filtration
import Definitions.hex_b4.hex_b9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CycInertia
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_bc.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open NumberField DirichletCharacter IsCyclotomicExtension.Rat
open scoped Pointwise
variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem KStar.Ram.natAbs_discr_eq_finprod_conductor (E : IntermediateField ℚ K) :
    (discr E).natAbs = ∏ᶠ ψ : fieldChars N E, (ψ : DirichletCharacter ℂ N).conductor ∧
      Real.log (rootDiscr E) = logRootDiscChar (fieldChars N E) ∧
      (discr E).natAbs.primeFactors = (fieldCond (fieldChars N E)).primeFactors := by sorry
