-- Prove2me | Theorems.hex_3c.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutMP_capa_Tvl_mul_1
-- name    : Formalism.FourierDecayAlt.P.CutMP.capa_Tvl_mul_1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:52:45.193854+00:00
-- url     : https://prove2.me/theorems/3ccc93f0-30b6-5e0b-be6e-82f1ce381501
-- title:
--   Cut MP: capa Tvl mul 1
-- statement:
--   The Cut MP construction uses the capa Tvl mul 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAVTr.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAVTr.lean#L34-L36

import Definitions.hex_a8.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapA
import Definitions.hex_be.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRModelV
import Definitions.hex_b1.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRDrTr
import Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi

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
open Gauge Gauge.VLem
noncomputable section
variable (P : M.Par) (L : R.LevelData (MA.A P (MA.DQ P)) P.r)

theorem Formalism.FourierDecayAlt.P.CutMP.capa_Tvl_mul_1 (Y : ℂ) (l : Fin P.r) (V : Matrix (Fin 2) (Fin 2) (MA.A P (MA.DQ P))) :
    (L.Tvl Y l * V) 1 0 = L.cbi l * V 0 0 := by sorry
