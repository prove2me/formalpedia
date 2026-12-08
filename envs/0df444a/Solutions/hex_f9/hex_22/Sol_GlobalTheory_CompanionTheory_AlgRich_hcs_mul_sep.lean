-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlgRich.hcs_mul_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:11:31.377492+00:00
-- url     : https://prove2.me/submissions/0e2fd9f4-bfb8-466c-a295-d282dc9c8c52

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_04.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperateMultiplierPreservesSchwartz
import Definitions.hex_14.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroCoefficientTotal
import Definitions.hex_3f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEqSmulOfInvariant
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnipotentAtTauMemStabilizer
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSmallCompactLevelSymplecticCharacterTrivia
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_54.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntOffOfSmul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_05.hex_91.Thm_GlobalTheory_TruncKer_WittFrame_IsGood_isCompact
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology SchwartzMap
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlgRich
variable {D : D7}
namespace GlobalTheory.CompanionTheory.AlgRich
theorem _root_.solution {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    (L : X ≃ₜ A × B) {g₁ : A → ℂ} {g₂ : B → ℂ} (h₁ : HasCompactSupport g₁) (h₂ : HasCompactSupport g₂) :
    HasCompactSupport (fun x => g₁ (L x).1 * g₂ (L x).2) := by
  have hK : IsCompact (L ⁻¹' (tsupport g₁ ×ˢ tsupport g₂)) :=
    L.isCompact_preimage.2 (h₁.isCompact.prod h₂.isCompact)
  have hC : IsClosed (L ⁻¹' (tsupport g₁ ×ˢ tsupport g₂)) :=
    ((isClosed_tsupport _).prod (isClosed_tsupport _)).preimage L.continuous
  refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => ?_) hC)
  have hx' : g₁ (L x).1 * g₂ (L x).2 ≠ 0 := hx
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx'), subset_tsupport _ (right_ne_zero_of_mul hx')⟩
end GlobalTheory.CompanionTheory.AlgRich
