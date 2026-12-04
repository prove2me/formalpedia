-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.QQA.entry_operator_preserves_tests
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:10:10.296009+00:00
-- url     : https://prove2.me/submissions/48325078-ed09-4b30-bdc9-846dae1c63e8

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_37.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSQQAdj
import Theorems.hex_2f.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutSE_QQA_t_zero_near

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ContDiff InnerProductSpace ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.QQA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE.QQA
theorem _root_.solution (X : ActualOps k r z z' π π') (Y : ℂ) (a b : Fin 2) {Ψ : RadSp k r z z' π π'} (hΨ : RTest Ψ) :
    RTest (X.t Y a b Ψ) := by
  obtain ⟨K, hK, hKD, h0⟩ := hΨ
  refine ⟨K, hK, hKD, fun x hx => ?_⟩
  have hO : IsOpen {g : Mx k r | (x.1, g) ∉ K} :=
    hK.isClosed.isOpen_compl.preimage (continuous_const.prodMk continuous_id)
  exact t_zero_near X Ψ Y a b hO (show (x.1, x.2) ∉ K from hx) fun g hg => h0 (x.1, g) hg.2
end Formalism.FourierDecayAlt.P.CutSE.QQA
