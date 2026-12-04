-- Prove2me | Theorems.hex_47.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_cp_td
-- name    : Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_td
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:14.962749+00:00
-- url     : https://prove2.me/theorems/4737a199-aa10-54e9-b77b-6b050ee0bee0
-- title:
--   Cont Pf: cp td
-- statement:
--   The Cont Pf construction uses the cp td property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean#L133-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean#L133-L172

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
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
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.ContPf
variable {R : Type*} [Ring R] (a c d : ℕ → R)
variable {a c d}

theorem Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_td (h : Sep a c d) (r : ℕ) : ∀ m, m ≤ r →
    td a c d r m 0 = K a c d (r - m) m ∧ td a c d r (m + 1) 1 = (if m + 1 ≤ r then d (r - 1) * K a c d (r - (m + 1)) m else 0)
  := by sorry
