-- Prove2me | solution 1 for GlobalTheory.GaugeSdMain.sdR_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:30:00.704088+00:00
-- url     : https://prove2.me/submissions/45b50e03-de91-40a8-9f49-8ccac2494a28

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_e4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyRealStatement
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyRealStatement
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedActionStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
import Definitions.hex_60.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNormalizedLocalHaarSelfDualStatement
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdelesStatement
import Definitions.hex_59.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualCompSelfAdjointStatement
import Definitions.hex_c3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlaceStatement
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualMeasureGlobalConstRankOnly
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_GaugeEx_modu_basic
import Theorems.hex_77.hex_0d.Thm_GlobalTheory_T_selfDual_sqrt_smul_comp_of_invariant
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeSdMain
namespace GlobalTheory.GaugeSdMain
theorem _root_.solution (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    (ψ0 ψ : R → ℂ) (a : R) (ha : IsUnit a) (h : ∀ x, ψ x = ψ0 (a * x)) (ν : Measure R)
    (hν : SdR R ψ0 ν) : SdR R ψ (NNReal.sqrt (modu R a) • ν) := by
  obtain ⟨hpos, hm⟩ := (GlobalTheory.GaugeEx.modu_basic R).1 a ha
  have h1 := GlobalTheory.T.selfDual_sqrt_smul_comp_of_invariant R ν (fun s t => ψ0 (s * t)) (mulHomeo ha.unit) (modu R a) hpos.ne'
    (hm ν hν.1) (fun x y => by
      show ψ0 (x * (a * y)) = ψ0 ((a * x) * y)
      congr 1; ring) hν
  have h2 : (fun s t : R => ψ (s * t)) = fun x y => ψ0 (x * mulHomeo ha.unit y) := by
    funext x y
    show ψ (x * y) = ψ0 (x * (a * y))
    rw [h]; congr 1; ring
  unfold SdR
  rw [h2]
  exact h1
end GlobalTheory.GaugeSdMain
