-- Prove2me | solution 1 for GlobalTheory.HermitianSkewAdaptation.cast_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T04:23:21.930391+00:00
-- url     : https://prove2.me/submissions/a1f0f12d-d660-4b1b-8296-d4c651ee6ad4

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_3d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneSplit
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirst
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSuccessorCoefficients
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HermitianSkewAdaptation
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.PlaneSkew
open GlobalTheory.AdelicU (IsSplitBasis)
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.HermitianSkewAdaptation
theorem _root_.solution (B : Base F E) {a b n : ℕ} (hn : n = b + 2) (Γ : Geo σ a n) (Γ₁ : Geo σ a b) (H : Plane E n b)
    (H' : Plane E (a + n) (a + b)) (R : RealMaps F a n) (h1 : Γ₁.V = Γ.V) (h2 : Γ₁.p = Γ.p) (h3 : Γ₁.q + 1 = Γ.q)
    (h4 : H.IsAdapted σ B Γ.V' Γ₁.V' 0 (b + 1)) (h5 : H'.IsAdapted σ B Γ.W Γ₁.W a (a + b + 1)) :
    ∃ (Γ' : Geo σ a (b + 2)) (K : Plane E (b + 2) b) (K' : Plane E (a + (b + 2)) (a + b)) (R' : RealMaps F a (b + 2)),
      Γ₁.V = Γ'.V ∧ Γ₁.p = Γ'.p ∧ Γ₁.q + 1 = Γ'.q ∧ K.IsAdapted σ B Γ'.V' Γ₁.V' 0 (b + 1) ∧
      K'.IsAdapted σ B Γ'.W Γ₁.W a (a + b + 1) ∧
      ∀ X κ, GlobalTheory.SqStepK.HasConstR B Γ R X κ → GlobalTheory.SqStepK.HasConstR B Γ' R' X κ := by
  subst hn
  exact ⟨Γ, H, H', R, h1, h2, h3, h4, h5, fun _ _ h => h⟩
end GlobalTheory.HermitianSkewAdaptation
