-- Prove2me | Theorems.hex_2d.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_nset_wv
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCB.nset_wv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:51.293507+00:00
-- url     : https://prove2.me/theorems/2dcd33af-1095-594c-af3d-734b688d3844
-- title:
--   RInv CB: nset wv
-- statement:
--   The RInv CB construction uses the nset wv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L432-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L432-L472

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

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCB.nset_wv {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hm : m ∈ Nset k r) {p : Fin (2 * r + k + 1)} (hp : p.val ≤ r) :
    m *ᵥ wv k r z p = wv k r z p + ∑ i, (if i.val < p.val then (m *ᵥ wv k r z p) i else 0) • bvec i := by sorry
