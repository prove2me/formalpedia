-- Prove2me | solution 1 for GlobalTheory.PolFan.StarDen.rcone_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:02:12.93788+00:00
-- url     : https://prove2.me/submissions/70cad043-3869-4da2-ab86-d6cf1c19ae7e

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberField
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthCommonDenominatorRankLe
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_PolFan_StarDen_rcone_smul
import Theorems.hex_27.hex_80.Thm_GlobalTheory_PolFan_StarDen_rcone_gen
import Theorems.hex_a7.hex_64.Thm_GlobalTheory_PolFan_StarDen_rcone_sum
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarDen
variable {X : Type} [AddCommGroup X] {m m' : ℕ}
namespace GlobalTheory.PolFan.StarDen
theorem _root_.solution {γ : Fin m → LinearMap.BilinForm ℤ X} {γ' : Fin m' → LinearMap.BilinForm ℤ X}
    (h : ∀ i, ∃ j, γ i = γ' j) {B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ} (hB : B ∈ rcone γ) : B ∈ rcone γ' := by
  obtain ⟨t, ht, rfl⟩ := hB
  refine rcone_sum _ _ fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact rcone_smul (rcone_gen γ' j) (ht i)
end GlobalTheory.PolFan.StarDen
