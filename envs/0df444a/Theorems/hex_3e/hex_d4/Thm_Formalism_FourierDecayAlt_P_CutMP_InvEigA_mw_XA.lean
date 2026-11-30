-- Prove2me | Theorems.hex_3e.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_mw_XA
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEigA.mw_XA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:53.094978+00:00
-- url     : https://prove2.me/theorems/3ed4e9df-1429-5999-b176-a72ce77ee7a5
-- title:
--   Inv Eig A: mw XA
-- statement:
--   The Inv Eig A construction uses the mw XA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean#L63-L66

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_d2.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEigA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
variable {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r}

theorem Formalism.FourierDecayAlt.P.CutMP.InvEigA.mw_XA (hw : w ∈ UWset k r z') (hm : m ∈ Nset k r) (i q : Fin (2 * r + k + 1)) (hi : r ≤ i.val)
    (hq : q.val < r) : (m * w) i q = 0 := by sorry
