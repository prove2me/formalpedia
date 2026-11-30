-- Prove2me | Theorems.hex_46.hex_01.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_r_ge_six
-- name    : Formalism.MainNotions.N.CuspidalLatticeIdempotents.r_ge_six
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:31:48.516056+00:00
-- url     : https://prove2.me/theorems/460132ff-8d95-4a32-abc3-c3b5886137ce
-- title:
--   Cuspidal Lattice Idempotents: r ge six
-- statement:
--   The Cuspidal Lattice Idempotents construction uses the r ge six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean#L52-L56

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

theorem Formalism.MainNotions.N.CuspidalLatticeIdempotents.r_ge_six (D : D7) : 6 ≤ D.R.r := by sorry
