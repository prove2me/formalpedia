-- Prove2me | solution 1 for SheetDecomposition.One.int_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:29.151703+00:00
-- url     : https://prove2.me/submissions/157841a8-3da2-4902-9e44-facfb6a6e24b

import Definitions.hex_da.hex_fa.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifEx2
import Definitions.hex_5b.hex_1e.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceB
import Definitions.hex_50.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointGenericFibreStatement
import Definitions.hex_43.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericOfSmoothSurjectiveStatement
import Definitions.hex_d4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSurjectiveOpenImmersionStatement
import Definitions.hex_ad.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsResolutionGenericFibreStatement
import Definitions.hex_cc.hex_75.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePiece
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open SheetDecomposition.One
namespace SheetDecomposition.One
theorem _root_.solution (F : Type) [Field F] [NumberField F] : Function.Injective (algebraMap (𝓞 F) F) ∧ IsNoetherianRing (𝓞 F) ∧
    ∀ x : F, ∃ a b : 𝓞 F, algebraMap (𝓞 F) F b ≠ 0 ∧ x * algebraMap (𝓞 F) F b = algebraMap (𝓞 F) F a := by
  refine ⟨IsFractionRing.injective _ _, inferInstance, fun x => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have : algebraMap (𝓞 F) F b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  exact ⟨a, b, this, div_mul_cancel₀ _ this⟩
end SheetDecomposition.One
