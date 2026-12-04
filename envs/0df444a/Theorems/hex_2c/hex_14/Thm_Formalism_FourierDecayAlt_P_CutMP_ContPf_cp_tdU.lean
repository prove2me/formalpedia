-- Prove2me | Theorems.hex_2c.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_cp_tdU
-- name    : Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_tdU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:37.605362+00:00
-- url     : https://prove2.me/theorems/2c145500-5430-50ba-9ff8-0f132a1082b2
-- title:
--   Cont Pf: cp td U
-- statement:
--   The Cont Pf construction uses the cp td U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean#L236-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean#L236-L261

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

theorem Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_tdU (Y : ℂ) (b : Fin 2) : ∀ m, ∀ f : WSm r X,
    tdU r Y m b (f : (Fin r → ℂ) → X) = ((td (aS X Y) (eS X · 1) (eS X · 2) r m b f : WSm r X) : (Fin r → ℂ) → X)
  := by sorry
