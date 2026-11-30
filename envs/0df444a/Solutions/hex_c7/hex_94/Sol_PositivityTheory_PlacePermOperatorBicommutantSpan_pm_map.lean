-- Prove2me | solution 1 for PositivityTheory.PlacePermOperatorBicommutantSpan.pm_map
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T05:04:49.934976+00:00
-- url     : https://prove2.me/submissions/3ba6137d-205d-454c-a2a8-dbd57e60e287

import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_cb.hex_c7.Def_Development_WeilBound_CoreStatements_ThetaDilations_ParAlg
import Theorems.hex_ec.hex_69.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_blk_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW Matrix
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
variable {K : Type} [CommRing K] {M : ℕ}
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution {L : Type} [CommRing L] (φ : K →+* L) (a b d : K) (r w : Fin M → K) (U : Matrix (Fin M) (Fin M) K) :
    (pm a b r d w U).map φ = pm (φ a) (φ b) (φ ∘ r) (φ d) (φ ∘ w) (U.map φ) := by
  simp only [pm, blk_map, map_zero]
  congr 1 <;> exact funext fun _ => map_zero φ
end PositivityTheory.PlacePermOperatorBicommutantSpan
