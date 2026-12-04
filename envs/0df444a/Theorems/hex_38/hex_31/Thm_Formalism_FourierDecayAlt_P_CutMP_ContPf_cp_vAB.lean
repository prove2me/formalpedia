-- Prove2me | Theorems.hex_38.hex_31.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_cp_vAB
-- name    : Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_vAB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:54:16.576361+00:00
-- url     : https://prove2.me/theorems/3831cac7-6cb0-55bd-b518-2b1e080fd027
-- title:
--   Cont Pf: cp v AB
-- statement:
--   The Cont Pf construction uses the cp v AB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean#L222-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean#L222-L234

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
variable {r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_vAB (Y : ℂ) : ∀ i, i ≤ r → ∀ f : WSm r X,
    (Q.vAB r Y i).1 (f : (Fin r → ℂ) → X) = (((bu (aS X Y) (eS X · 1) (eS X · 2) i).1 f : WSm r X) : (Fin r → ℂ) → X) ∧
      (Q.vAB r Y i).2 (f : (Fin r → ℂ) → X) = (((bu (aS X Y) (eS X · 1) (eS X · 2) i).2 f : WSm r X) : (Fin r → ℂ) → X)
  := by sorry
