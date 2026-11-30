-- Prove2me | solution 1 for GroundTheory.LocalField.map_ltSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:57:10.306871+00:00
-- url     : https://prove2.me/submissions/e9af37b4-f460-46c6-89e4-c245714b8202

import Mathlib
import Definitions.hex_b0.hex_6f.Def_GroundTheory_LocalFields_LubinTateReciprocity_RootEval
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_4a.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_powerSeries_map_sigma_map_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
variable (hπ : Irreducible π)
variable (B : Type*) [CommRing B] [Algebra 𝒪[K] B]
variable {B}
namespace GroundTheory.LocalField
theorem _root_.solution (φ : B →ₐ[𝒪[K]] B) (a : 𝒪[K]) :
    PowerSeries.map (φ : B →+* B) (ltSeries hπ B a) = ltSeries hπ B a :=
  powerSeries_map_sigma_map_algebraMap φ _
end GroundTheory.LocalField
