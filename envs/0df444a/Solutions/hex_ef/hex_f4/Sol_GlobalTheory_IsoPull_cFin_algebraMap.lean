-- Prove2me | solution 1 for GlobalTheory.IsoPull.cFin_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:05:33.115484+00:00
-- url     : https://prove2.me/submissions/e937ea52-27ec-424a-a43d-03bc4afeae67

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Theorems.hex_c7.hex_59.Thm_GlobalTheory_IsoPull_ringEquivPlaceCorrespondence_placeUnder
import Theorems.hex_54.hex_5f.Thm_GlobalTheory_IsoPull_pLoc_cFin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IsoPull
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
variable {e : K ≃+* M} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 M)}
namespace GlobalTheory.IsoPull
theorem _root_.solution (e : K ≃+* M) (x : K) : cFin e (algebraMap K _ x) = algebraMap M _ (e x) :=
  FiniteAdeleRing.ext _ fun w => (pLoc_cFin (ringEquivPlaceCorrespondence_placeUnder e w) _).trans (cLoc_algebraMap (ringEquivPlaceCorrespondence_placeUnder e w) x)
end GlobalTheory.IsoPull
