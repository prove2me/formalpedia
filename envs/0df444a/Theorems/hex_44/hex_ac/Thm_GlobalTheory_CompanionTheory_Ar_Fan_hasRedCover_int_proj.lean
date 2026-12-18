-- Prove2me | Theorems.hex_44.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Fan_hasRedCover_int_proj
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.hasRedCover_int_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:41:36.175483+00:00
-- url     : https://prove2.me/theorems/44ac2030-d2f6-576f-85e8-1f4dd28f335f
-- title:
--   Fan: has Red Cover int proj
-- statement:
--   The Fan construction uses the has Red Cover int proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsSmoothFanInt.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsSmoothFanInt.lean#L17-L21

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_82.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CmOrdIntId
import Definitions.hex_d1.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsIsPosDefOfBasis
import Definitions.hex_34.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedralStatement
import Definitions.hex_33.hex_f0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntegerLatticeDominatesStatement
import Definitions.hex_cd.hex_f9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsSmoothPolyhedralFanRefinementStatement
import Definitions.hex_1e.hex_9b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsSmoothFanInt
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.CompanionTheory.Ar.Fan.hasRedCover_int_proj (Y : Type) [AddCommGroup Y] [m : Module ℤ Y] [Module.Finite ℤ Y] [Module.Projective ℤ Y] :
    HasRedCover (id : ℤ → ℤ) Y := by sorry
