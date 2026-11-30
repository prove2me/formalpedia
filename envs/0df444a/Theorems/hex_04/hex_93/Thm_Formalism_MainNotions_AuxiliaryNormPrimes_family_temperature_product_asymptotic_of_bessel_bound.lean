-- Prove2me | Theorems.hex_04.hex_93.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_family_temperature_product_asymptotic_of_bessel_bound
-- name    : Formalism.MainNotions.AuxiliaryNormPrimes.family_temperature_product_asymptotic_of_bessel_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:42:47.623524+00:00
-- url     : https://prove2.me/theorems/0493f70d-f9ff-5caa-9d0d-120f8f6207d7
-- title:
--   Auxiliary Norm Primes: family temperature product asymptotic of bessel bound
-- statement:
--   The Auxiliary Norm Primes construction uses the family temperature product asymptotic of bessel bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L744-L748
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L744-L748

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.AuxiliaryNormPrimes.family_temperature_product_asymptotic_of_bessel_bound (Cg cb Cu cT CT C0 : ℝ) (h27 : LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm C0 Cg cb Cu cT CT) (hE : EpsTF Fm Cg cb Cu cT CT C0) :
    AuxiliaryNormPrimes.FamilyTemperatureProductAsymptotic Fm Cg cb Cu cT CT C0 := by sorry
