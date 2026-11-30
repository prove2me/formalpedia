-- Prove2me | Theorems.hex_0f.hex_65.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_omBlock_eq
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.omBlock_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:17:12.939027+00:00
-- url     : https://prove2.me/theorems/0f652ba9-c51a-5755-8597-077e061673b0
-- title:
--   Om: om Block eq
-- statement:
--   The Om construction uses the om Block eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L285-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L285-L370

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om

theorem Formalism.FourierDecayAlt.P.PBJ.Om.omBlock_eq (β : ℂ) (n : ℕ) (t c : ℂ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Φ : G.Mat (n + 1) → V) :
    G.OmBlock β n Φ t c = (((Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ (Fintype.card (Fin n) +
        (Fintype.card (G.UT n) + Fintype.card (Fin n))) : NNReal) : ℝ) : ℂ) •
      U.PhiTop (p := n + 1) (s := 0) β (σB n) (Fub.dQ (fun _ : Fin n => t) (fun _ : Fin 1 => c)) Φ
        (fun x => x.elim0) := by sorry
