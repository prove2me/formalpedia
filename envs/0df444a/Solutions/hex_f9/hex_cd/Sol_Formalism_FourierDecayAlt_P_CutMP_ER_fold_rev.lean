-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.fold_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:55:15.276009+00:00
-- url     : https://prove2.me/submissions/3ca91e00-21f5-44b8-b7c0-2f0e02348aac

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Theorems.hex_7a.hex_67.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_fold_push

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution (hSm : CVSmooth) (hCg : CVCongr) (hCm : CVComm) (s : ℂ) :
    ∀ (a : List (Bool × ℝ)) (H : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) H →
      EqG (a.reverse.foldr (opL k r s) H) (a.foldr (opL k r s) H)
  | [], _, _ => fun _ _ => rfl
  | x :: a, H, h => by
    intro g hg
    rw [List.reverse_cons, List.foldr_append]
    show (a.reverse.foldr (opL k r s) (opL k r s x H)) g = (opL k r s x (a.foldr (opL k r s) H)) g
    rw [solution hSm hCg hCm s a (opL k r s x H) (hSm k r Wp Wq s _ H h) g hg]
    exact fold_push hSm hCg hCm s x a H h g hg
end Formalism.FourierDecayAlt.P.CutMP.ER
