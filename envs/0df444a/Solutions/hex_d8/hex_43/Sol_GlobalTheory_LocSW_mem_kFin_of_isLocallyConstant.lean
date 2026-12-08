-- Prove2me | solution 1 for GlobalTheory.LocSW.mem_kFin_of_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:12:21.252814+00:00
-- url     : https://prove2.me/submissions/9234b1fb-aa20-426b-8d8f-ecef19950e6d

import Mathlib
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LocSW
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) (om : G →* Module.End ℂ V) (K : Subgroup G)
variable {S om K}
namespace GlobalTheory.LocSW
theorem _root_.solution [TopologicalSpace G] (hK : IsCompact (K : Set G)) {φ : V} (hφ : φ ∈ S)
    (h : IsLocallyConstant fun g => om g φ) : φ ∈ kFin S om K := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hf := (h.comp_continuous (continuous_subtype_val : Continuous fun k : K => (k : G))).range_finite
  exact ⟨hφ, (kFin_iff om K _).2 ⟨_, FiniteDimensional.span_of_finite ℂ hf, fun k hk =>
    Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩⟩
end GlobalTheory.LocSW
