-- Prove2me | Theorems.hex_1a.hex_8e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ipA_smul_right
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.ipA_smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:14:23.970483+00:00
-- url     : https://prove2.me/theorems/1a8e5f5a-a35b-52db-beb5-7dd687cff873
-- title:
--   JA: ip A smul right
-- statement:
--   The JA construction uses the ip A smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L165-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L165-L170

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Theorems.hex_1c.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_smul_right
import Theorems.hex_99.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ipA_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
variable (P : M.Par)
variable {P}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.ipA_smul_right (c : ℂ) (U V : M.Ty P → MA.SmQ P.r P.TT) :
    MA.ipA P U (c • V) = conj c * MA.ipA P U V := by sorry
