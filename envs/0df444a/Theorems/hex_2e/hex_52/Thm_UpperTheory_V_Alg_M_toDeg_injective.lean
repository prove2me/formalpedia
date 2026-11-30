-- Prove2me | Theorems.hex_2e.hex_52.Thm_UpperTheory_V_Alg_M_toDeg_injective
-- name    : UpperTheory.V.Alg.M.toDeg_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:25:13.341789+00:00
-- url     : https://prove2.me/theorems/2e52d571-9a30-5601-8fe4-3a9b66d57f11
-- title:
--   M: to Deg injective
-- statement:
--   The M construction uses the to Deg injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/ToDegInjective.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/ToDegInjective.lean#L55-L56

import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.MainNotions.V.Pf.V2.Calc
open UpperTheory UpperTheory.V UpperTheory.V.Alg UpperTheory.V.Alg.M
variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A] {k : ℕ} (N : Fin k → Submodule B A)

theorem UpperTheory.V.Alg.M.toDeg_injective : Function.Injective (toDeg (k := k)) := by sorry
