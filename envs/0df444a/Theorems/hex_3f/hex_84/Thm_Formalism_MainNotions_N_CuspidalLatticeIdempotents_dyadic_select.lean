-- Prove2me | Theorems.hex_3f.hex_84.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_dyadic_select
-- name    : Formalism.MainNotions.N.CuspidalLatticeIdempotents.dyadic_select
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:42:53.860599+00:00
-- url     : https://prove2.me/theorems/3f842b7f-5c16-4572-8b98-4ac1cb152076
-- title:
--   Cuspidal Lattice Idempotents: dyadic select
-- statement:
--   The Cuspidal Lattice Idempotents construction uses the dyadic select property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean#L133-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean#L133-L197

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_19.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesOverLiterature_RayPrimeCountAllToSquarefree
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.CuspidalLatticeIdempotents.dyadic_select (D : D7) (X κ : ℝ) (J : ℕ) (hX : 0 < X) (hκ : 0 < κ)
    (hlow2t : X / 2 ^ J < 2 * (X * κ)) (hA8 : 8 * (X * κ) ≤ (ArithmeticCylinders.admissiblePrimesLE D X : ℝ)) :
    ∃ j ∈ Finset.range J, X / 2 ^ (j + 1) * κ ≤ (ArithmeticCylinders.admissiblePrimesDyadic D (X / 2 ^ (j + 1)) : ℝ) := by sorry
