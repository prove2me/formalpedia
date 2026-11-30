-- Prove2me | Theorems.hex_0e.hex_a5.Thm_Formalism_FourierDecayAlt_P_UnipotentHaarMeasurability_G_zeroCaseDD_of
-- name    : Formalism.FourierDecayAlt.P.UnipotentHaarMeasurability.G.zeroCaseDD_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T02:58:06.282341+00:00
-- url     : https://prove2.me/theorems/0ea569ce-61a3-463d-a884-c8758baad3e4
-- title:
--   G: zero Case DD of
-- statement:
--   The G construction uses the zero Case DD of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/VanishingOfL2Equivariant.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/VanishingOfL2Equivariant.lean#L43-L47

import Definitions.hex_0d.hex_14.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingReduction
import Definitions.hex_67.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishingOfL2Equivariant
import Definitions.hex_5a.hex_d9.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_VanishingOfL2Equivariant
import Theorems.hex_49.hex_a0.Thm_Formalism_FourierDecayAlt_P_UnipotentHaarMeasurability_zeroCaseDD_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 3200000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.UnipotentHaarMeasurability
open Formalism.FourierDecayAlt.ThreeDimData
open Formalism.FourierDecayAlt.P.UnipotentHaarMeasurability.G

theorem Formalism.FourierDecayAlt.P.UnipotentHaarMeasurability.G.zeroCaseDD_of (hBC : CompanionTheory.D.Upq.BesselFunctionalConstruction.BeConv) (hNI : CompanionTheory.D.Upq.BesselFunctionalConstruction.NormIdSm) (hSch : SchurH) : CompanionTheory.D.Upq.BesselFunctionalConstruction.ZeroCaseDD := by sorry
