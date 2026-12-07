-- Prove2me | Theorems.hex_07.hex_17.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_double
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.double
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:35:48.042865+00:00
-- url     : https://prove2.me/theorems/07170a82-7ea2-58e7-9217-6ae071d6bdfc
-- title:
--   Unramified From Splitting Criterion: double
-- statement:
--   The Unramified From Splitting Criterion construction uses the double property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/Double.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/Double.lean#L80-L89

import Mathlib
import Definitions.hex_ff.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ThreeApartOf
import Definitions.hex_bf.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianOverSubfield
import Definitions.hex_33.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalCoreLeFixingSubgroupNormalClosure
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_01.hex_a9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemRealOfSq
import Definitions.hex_a3.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_Double
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.RealGal GlobalTheory.UnitaryBC
open scoped Pointwise
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.double : Double := by sorry
