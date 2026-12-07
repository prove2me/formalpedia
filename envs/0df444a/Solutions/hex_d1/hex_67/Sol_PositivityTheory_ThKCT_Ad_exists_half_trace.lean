-- Prove2me | solution 1 for PositivityTheory.ThKCT.Ad.exists_half_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:11.06627+00:00
-- url     : https://prove2.me/submissions/533cecc3-e315-47e2-8839-eb42a272f4bc

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_43.hex_8b.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceArch
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_af.hex_c1.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceAd
import Theorems.hex_c9.hex_56.Thm_PositivityTheory_ThKCT_Ad_trace_nondeg
import Theorems.hex_f5.hex_3a.Thm_Formalism_HermitianLatticeCounting_P_exists_half
import Theorems.hex_03.hex_a6.Thm_PositivityTheory_ThKCT_Arch_exists_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ad
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Arch
variable {F : Type} [Field F] [NumberField F] {κ κ₁ : Type} [Fintype κ] [Fintype κ₁]
namespace PositivityTheory.ThKCT.Ad
theorem _root_.solution : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : mixedSpace F, x ≠ 0 → ∃ a, ‖a‖ * ‖x‖ ≤ K ∧
    Algebra.trace ℝ (mixedSpace F) (x * a) = 1 / 2 :=
  exists_half ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := mixedSpace F) (F' := ℝ)).toLinearMap ∘ₗ
    Algebra.traceForm ℝ (mixedSpace F)) fun x hx => trace_nondeg x fun y => DFunLike.congr_fun hx y
end PositivityTheory.ThKCT.Ad
