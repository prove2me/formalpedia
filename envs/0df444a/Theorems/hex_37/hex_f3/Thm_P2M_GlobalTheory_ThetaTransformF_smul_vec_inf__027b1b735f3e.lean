-- Prove2me | Theorems.hex_37.hex_f3.Thm_P2M_GlobalTheory_ThetaTransformF_smul_vec_inf__027b1b735f3e
-- name    : P2M_GlobalTheory_ThetaTransformF_smul_vec_inf__027b1b735f3e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:33.66713+00:00
-- url     : https://prove2.me/theorems/37f345ae-e285-52ee-833a-9d1c3f9cbfa3
-- title:
--   P2 M Global Theory Theta Transform F smul vec inf  027b1b735f3e: P2 M Global Theory Theta Transform F smul vec inf  027b1b735f3e
-- statement:
--   The P2 M Global Theory Theta Transform F smul vec inf  027b1b735f3e construction uses the P2 M Global Theory Theta Transform F smul vec inf  027b1b735f3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAMulEqZeroIffSnd.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAMulEqZeroIffSnd.lean#L127-L129

import Mathlib
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAMulEqZeroIffSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransformF
open Formalism.IndefR.DatumF GlobalTheory.ThetaTransform GlobalTheory.SWQ
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
omit [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThetaTransformF_smul_vec_inf__027b1b735f3e {N : ℕ} (u : Fin N → AF F) : pairA F 1 0 • u = 0 ↔ inf u = 0 := by sorry

alias «GlobalTheory».«ThetaTransformF».«smul_vec_inf'» := P2M_GlobalTheory_ThetaTransformF_smul_vec_inf__027b1b735f3e
