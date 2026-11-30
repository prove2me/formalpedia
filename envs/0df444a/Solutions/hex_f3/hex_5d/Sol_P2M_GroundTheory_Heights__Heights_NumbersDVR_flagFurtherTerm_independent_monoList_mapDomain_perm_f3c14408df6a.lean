-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_monoList_mapDomain_perm_f3c14408df6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:17:16.451123+00:00
-- url     : https://prove2.me/submissions/465b8315-1dcb-482b-b2f4-942833fa6633

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_54.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_coe_monoList_7154a67616a7
import Theorems.hex_94.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_FlagTypings_coe_monoList_5c30c97751a1
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
theorem _root_.solution {m r : ℕ} {A : Type*} (deg : Fin r → A) (e : Fin m → Fin r)
    (ν : Fin m →₀ ℕ) :
    (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.monoList deg (Finsupp.mapDomain e ν)).Perm
      (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.monoList (deg ∘ e) ν) := by
  classical
  rw [← Multiset.coe_eq_coe, coe_monoList, coe_monoList, ← Finsupp.toMultiset_map, Multiset.map_map]
end GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
