-- Prove2me | solution 1 for PositivityTheory.ThKF0.rel_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:02.391569+00:00
-- url     : https://prove2.me/submissions/f4940377-7840-4e91-986f-54ad73c58e50

import Definitions.hex_6c.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CartanPos
import Definitions.hex_8f.hex_6e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsGaussBox
import Definitions.hex_da.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsRelationAdaptedVector
import Theorems.hex_43.hex_b1.Thm_PositivityTheory_ThKF0_rel_pure
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt Lib
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ r s r' s' i₀ i₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {B : Base F E} {H : Plane E d d₁}
namespace PositivityTheory.ThKF0
theorem _root_.solution (hB : B.IsGood σ) (hW : W.IsSkew σ B r' s') (hH : H.IsAdapted σ B W W₁ i₀ i₁) (e) (b : Fin n → AE F E) :
    ∃ a, At (evI F) a ∧ Rel B X W e (Matrix.vecMulVec b (incV F H.y)) (Matrix.vecMulVec a (incV F H.x)) := by
  choose c _ hc using fun w => (hH.cartan w).2
  exact rel_pure hB e c (fun w => by rw [hc w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, (hW.cartan w).1, Matrix.one_mulVec]) b
end PositivityTheory.ThKF0
