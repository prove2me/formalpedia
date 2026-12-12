-- Prove2me | solution 1 for GlobalTheory.T.balanced_nonneg_form_in_psd_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:24:21.302462+00:00
-- url     : https://prove2.me/submissions/5e8bb92c-0953-4ce5-a48b-c674ea07ce58

import Mathlib
import Definitions.hex_e2.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedNonnegFormInPsdCone
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedNonnegFormInPsdConeStatement
import Theorems.hex_37.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Fan_PsdConeMembership_toReal_mem_psdCone_of_nonneg
import Theorems.hex_4d.hex_91.Thm_GlobalTheory_PolFan_toReal_mem_psdCone_of_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X] (β : LinearMap.BilinForm ℤ X), β ∈ balForms bar X → (∀ y, 0 ≤ β y y) → toReal β ∈ psdCone bar X := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.PsdConeMembership.toReal_mem_psdCone_of_nonneg | exact GlobalTheory.CompanionTheory.Ar.Fan.PsdConeMembership.toReal_mem_psdCone_of_nonneg | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.PsdConeMembership.toReal_mem_psdCone_of_nonneg <;> assumption)
end _root_.GlobalTheory.T
