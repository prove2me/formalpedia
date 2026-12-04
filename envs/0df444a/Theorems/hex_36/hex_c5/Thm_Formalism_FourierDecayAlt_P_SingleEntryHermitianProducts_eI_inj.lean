-- Prove2me | Theorems.hex_36.hex_c5.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_eI_inj
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.eI_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:40.934018+00:00
-- url     : https://prove2.me/theorems/36c50cca-135b-5d96-aac0-7e27e9948b93
-- title:
--   Single Entry Hermitian Products: e I inj
-- statement:
--   The Single Entry Hermitian Products construction uses the e I inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L53-L54

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Theorems.hex_66.hex_58.Thm_AAInvW_eI_inj
import Theorems.hex_fd.hex_77.Thm_Formalism_FourierDecayAlt_P_Qx4_eI_inj
import Theorems.hex_f5.hex_8b.Thm_Formalism_FourierDecayAlt_P_Qx7_eI_inj
import Theorems.hex_52.hex_f9.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_eI_inj
import Theorems.hex_c2.hex_68.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.eI_inj {b c : Fin r} (h : eI k r b = eI k r c) : b = c := by sorry
