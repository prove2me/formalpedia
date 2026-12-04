-- Prove2me | Theorems.hex_0b.hex_00.Thm_GlobalTheory_IntOfFinExt_toIntOf_bijective
-- name    : GlobalTheory.IntOfFinExt.toIntOf_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:54:34.549159+00:00
-- url     : https://prove2.me/theorems/0b00dc2a-d6b9-5295-af85-31c6389561d5
-- title:
--   Int Of Fin Ext: to Int Of bijective
-- statement:
--   The Int Of Fin Ext construction uses the to Int Of bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRingEquivFinExtIntegersPadicIntOf.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRingEquivFinExtIntegersPadicIntOf.lean#L29-L40

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_13.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivFinExtIntegersPadicIntOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.IntOfFinExt

theorem GlobalTheory.IntOfFinExt.toIntOf_bijective (l : ℕ) [Fact l.Prime] (K : Loc.FinExt l) :
    Function.Bijective (toIntOf l K) := by sorry
