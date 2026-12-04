-- Prove2me | Theorems.hex_00.hex_4c.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_lastBlock_decay
-- name    : Formalism.FourierDecayAlt.P.LastBlockContinuity.lastBlock_decay
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:11:32.87973+00:00
-- url     : https://prove2.me/theorems/004c6b97-56b4-5494-9b12-50852ff1e17e
-- title:
--   Last Block Continuity: last Block decay
-- statement:
--   The Last Block Continuity construction uses the last Block decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L17-L48

import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem Formalism.FourierDecayAlt.P.LastBlockContinuity.lastBlock_decay (β : ℂ) (p s : ℕ) (hs : 1 ≤ s) (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ)
    (hd : ∀ i, d i ≠ 0) (Ψ : G.Mat (p + s) → V) (hΨ : PBJ.KCls Ψ) (a : ℝ) :
    ∃ K : ℝ, Continuous (U.PhiTop (p := p) (s := s) β σ d Ψ) ∧
      ∀ Z, ‖U.PhiTop (p := p) (s := s) β σ d Ψ Z‖ ≤ K * (1 + ‖Z‖) ^ (-a) := by sorry
