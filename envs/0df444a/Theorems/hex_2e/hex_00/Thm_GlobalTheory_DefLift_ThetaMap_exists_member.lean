-- Prove2me | Theorems.hex_2e.hex_00.Thm_GlobalTheory_DefLift_ThetaMap_exists_member
-- name    : GlobalTheory.DefLift.ThetaMap.exists_member
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:44:50.248615+00:00
-- url     : https://prove2.me/theorems/2e00a6d7-5a49-5a5c-8208-4787c6e65eb1
-- title:
--   Theta Map: exists member
-- statement:
--   The Theta Map construction uses the exists member property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsThetaLiftLinearMapCuspFormMultiplicity.lean#L106-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsThetaLiftLinearMapCuspFormMultiplicity.lean#L106-L158

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedHolomorphicFormEqMultiplicitySpaceValueStatement
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspFunOfTransvectionConstantTermsZeroStatement
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_11.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFiresIffThetaMultExists
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_d5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotVolumeNeZeroNeTop
import Definitions.hex_26.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VectorLevelCharacters
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_f7.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrreduStatement
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOfSmoothCuspidalUniformModerateStatement
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicTypeAtExtremalOfKEquivariantLoweringKStatement
import Definitions.hex_96.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaLiftContinuousInvariantHasDerivAtStatement
import Definitions.hex_59.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftDefiniteSmoothModerateGrowthAnnihilatedStatement
import Definitions.hex_29.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftDefiniteConstantTermEqZeroStatement
import Definitions.hex_64.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeValuesKilledByLoweringPartStatement
import Definitions.hex_d4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsModelHolomorphicIntegralExtremalWeightStatement
import Definitions.hex_88.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilledStatement
import Definitions.hex_dd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixedLaplacianKillsProductOfMinorsStatement
import Definitions.hex_6b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilFiniteVectorFixedPrincipalLevelCoeffSpaceStatement
import Definitions.hex_3f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropicStatement
import Definitions.hex_fe.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaLiftLinearMapCuspFormMultiplicity
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.ThetaMap
open GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions
variable {D : D7}
open Classical

theorem GlobalTheory.DefLift.ThetaMap.exists_member (hP : GlobalTheory.Published.CuspRapidDecay) {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
    {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hom : IsWeilDatumO ψ S T χS χT om)
    {θ : InfFam D} (hθ : IsInfFam θ) (hpos : ∀ τ, (gramAt D S τ).PosDef)
    {Sp : D.what₂.Tau → SPar} {M : DSModel T Sp} (hM : HolShape M) {w : D.what₂.Tau → Fin T.rank → ℤ} (hw : WtIs M w)
    {c : CoefA S} (hc : c.Is) (pt : PolF D T.rank S.rank →ₗ[ℂ] (WO S T → ℂ)) (hpt : ∀ P, IsThetaFunO ψ S T (pt P))
    {Δ : PolF D T.rank S.rank} {io : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] PolF D T.rank S.rank}
    (hio : IsIoW θ M c om (fun P => pt P) Δ io)
    (hΔ : ∀ τ, ∀ Z ∈ pMinus M τ, ∀ h, RderC θ T τ Z (fun g => thetaKO om h g (pt Δ)) = 0)
    {J : Set (GA D T)} (hJ : J ⊆ (GfC T : Set (GA D T)))
    (hJo : ∃ U : Subgroup (GA D T), IsOpen (U : Set (GA D T)) ∧ ∀ k ∈ U, k ∈ GfC T → k ∈ J)
    (hfix : ∀ k ∈ J, ∀ P, om (1, k) (pt P) = pt P) {χ : GA D T → ℂ} (hχ : ∀ k, χ k = 1)
    (hsupp : ∀ P h g ξ, IsoVec T ξ → ∃ n : ℕ, 0 < n ∧ ∃ a : Fin n → Fin S.rank → AE D,
      ∑ k, heisO ψ S T (along S T ξ (a k)) (om (h, g) (pt P)) = 0)
    {F : GA D S → c.W} (hF : Continuous F) (hFi : ∀ γ ∈ GQ S, ∀ h, F (γ * h) = F h)
    {ν : Measure (GA D S)} {𝓕 : Set (GA D S)} (hν : ν.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ S) 𝓕 ν) :
    ∃ Θ : MMap M, IsMultMap θ M J χ Θ ∧ ∀ v : ∀ ρ, lowT M ρ,
      Θ (fun ρ => (v ρ : M.sm ρ)) = lift om ν 𝓕 fun h => pt (io (PiTensorProduct.tprod ℂ v) (F h)) := by sorry
