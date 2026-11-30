-- Prove2me | Theorems.hex_19.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_lower
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCB.det_Mr_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:53.944871+00:00
-- url     : https://prove2.me/theorems/1983accf-83b5-579e-8001-c4c3d71b7e42
-- title:
--   RInv CB: det Mr lower
-- statement:
--   The RInv CB construction uses the det Mr lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L363-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L363-L396

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCB.det_Mr_lower (R0 R0' : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ)
    (v : Fin (r + k) → Fin (2 * r + k + 1) → ℂ) (d : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ)
    (h : ∀ p : Fin (2 * r + k + 1), p.val ≤ r →
      R0' p = R0 p + ∑ i, (if i.val < p.val then d p i else 0) • R0 i) :
    (Mr k r R0' v).det = (Mr k r R0 v).det := by sorry
