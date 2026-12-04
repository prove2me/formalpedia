-- Prove2me | solution 1 for P2M_GlobalTheory_NL_PoleCrys__L_comm_fcaa3eb5ad8d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:46:22.946512+00:00
-- url     : https://prove2.me/submissions/61d410e3-fae0-4a80-8b43-0c6c5ca2f12b

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiGamPowNeOne
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesDataLevIsExpansionAtZeta
import Definitions.hex_2a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxUnramifiedActsOnLetterIdempotentImage
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
import Definitions.hex_31.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModulePeriodMapToBcris
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachLatticeMatricesGammaPhi
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvaluationConvergentSeriesBcris
import Definitions.hex_5b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBeta
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZgFormulaStatement
import Definitions.hex_76.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocyclePolesFrobeniusQCrystalline
import Theorems.hex_76.hex_e3.Thm_P2M_GlobalTheory_NL_PoleCrys_constantCoeff__X_9e5a241f369e
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_e2.Thm_GlobalTheory_HWL_Cmp_map_algHom_eq
import Theorems.hex_fd.hex_9d.Thm_GlobalTheory_HWL_Cmp_ringHom_ext_of_X
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PoleCrys
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {s : ℕ} {Γ : WGam PD LL O v n s} {R : WSer Γ}
namespace GlobalTheory.NL.PoleCrys
theorem _root_.solution (R : WSer Γ) (g h : Γ.Gam) (a : LetA LL n) : γL R g (γL R h a) = γL R h (γL R g a) := by
  have key : ∀ g h : Γ.Gam, PowerSeries.substAlgHom (hasSubst_γ R g)
      ((PowerSeries.substAlgHom (hasSubst_γ R h) : PowerSeries LL →ₐ[LL] PowerSeries LL) PowerSeries.X) =
      PowerSeries.map (algebraMap O LL) (R.γ₀ (g * h) PowerSeries.X) := by
    intro g h
    rw [PowerSeries.substAlgHom_X, map_mul, AlgHom.mul_apply]
    exact (map_algHom_eq (R.γ₀ g) (hasSubst_γ R g) (constantCoeff_γX R g) rfl _).symm
  funext k
  refine ringHom_ext_of_X
    ((PowerSeries.substAlgHom (hasSubst_γ R g) : PowerSeries LL →ₐ[LL] PowerSeries LL).comp
      (PowerSeries.substAlgHom (hasSubst_γ R h))).toRingHom
    ((PowerSeries.substAlgHom (hasSubst_γ R h) : PowerSeries LL →ₐ[LL] PowerSeries LL).comp
      (PowerSeries.substAlgHom (hasSubst_γ R g))).toRingHom (fun c => ?_) ?_ ?_ (a k)
  · exact (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm
  · exact (key g h).trans ((congrArg (fun x => PowerSeries.map (algebraMap O LL) (R.γ₀ x PowerSeries.X))
      (mul_comm g h)).trans (key h g).symm)
  · exact (congrArg PowerSeries.constantCoeff (key g h)).trans (constantCoeff_γX R _)
end GlobalTheory.NL.PoleCrys
