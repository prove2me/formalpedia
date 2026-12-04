-- Prove2me | Theorems.hex_3a.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_lint_le
-- name    : Formalism.FourierDecayAlt.P.CutBP.ew_lint_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:45:06.388655+00:00
-- url     : https://prove2.me/theorems/3ad1c6cc-1061-5be8-89e8-a467680052c1
-- title:
--   Cut BP: ew lint le
-- statement:
--   The Cut BP construction uses the ew lint le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L131-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L131-L181

import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.ew_lint_le (p : KB.Pl P Wp Wq) {A : ℝ} (hAB : B.AB P.k P.r ≤ A) (hT : JF.TransportedAlt P.k P.r A 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b : ℝ), B.InCC A 5 H → B.CCle A 4 H b →
      ∫⁻ c, ENNReal.ofReal (TBB.Ew p (fun _ => 1) H (P.r + 1) [] (TBB.bigPt P.r c)) ≤ ENNReal.ofReal (C * b * b) := by sorry
