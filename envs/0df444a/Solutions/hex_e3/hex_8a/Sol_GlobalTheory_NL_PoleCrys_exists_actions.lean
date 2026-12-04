-- Prove2me | solution 1 for GlobalTheory.NL.PoleCrys.exists_actions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:39:59.397477+00:00
-- url     : https://prove2.me/submissions/6022d41c-86f3-498b-b7cd-9e9df02f4328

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1b.hex_40.Thm_GlobalTheory_HWL_Cmp_PerMap_beta_map
import Theorems.hex_a5.hex_0a.Thm_GlobalTheory_HWL_Cmp_PerMap_map_map_comm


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
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l}
namespace GlobalTheory.NL.PoleCrys
theorem _root_.solution (K : FinExt l) {β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B} (hβ : IsBeta AI β) :
    ∃ (gA : ↥(GK K) → (RA LL →ₐ[↥(OL LL)] RA LL)) (φA : RA LL →ₐ[↥(OL LL)] RA LL),
      (∀ g r, inclR LL (gA g r) = AI.gRW LL (g : GQ l) (inclR LL r)) ∧
      (∀ g r, β (gA g r) = Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1)
        (((P.PD K).actB g).toAlgHom.restrictScalars ℚ_[l]) (β r)) ∧
      (∀ r, inclR LL (φA r) = φRW LL (inclR LL r)) ∧
      ∀ r, β (φA r) = Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) (P.PD K).φ (β r) := by
  refine ⟨fun g => Algebra.TensorProduct.map (AlgHom.id _ _) (AI.actWHom (g : GQ l)).toAlgHom,
    Algebra.TensorProduct.map (AlgHom.id _ _) (frobA l), fun g r => ?_, fun g r => ?_, fun r => ?_, fun r => ?_⟩
  · refine map_map_comm (inclWA l) _ _ (fun w => ?_) r
    ext k
    exact (autCb_alg l (AI.actT (g : GQ l)) (w.coeff k)).symm
  · exact beta_map β AI.ιA hβ _ _ (fun w => (AI.ιA_act g w).trans (P.PD_actB K g _).symm) r
  · refine map_map_comm (inclWA l) _ _ (fun w => ?_) r
    ext k
    exact map_pow (algebraMap (OCb l) (Cb l)) (w.coeff k) l
  · refine beta_map β AI.ιA hβ _ _ (fun w => ?_) r
    refine Eq.trans ?_ ((AI.ιA_φ w).trans (P.PD_φ K _).symm)
    rw [WittVector.frobenius_eq_map_frobenius]
    rfl
end GlobalTheory.NL.PoleCrys
