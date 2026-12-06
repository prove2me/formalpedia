-- Prove2me | Theorems.hex_0e.hex_15.Thm_GlobalTheory_ThKUTrUnit_conj_frame_unitary
-- name    : GlobalTheory.ThKUTrUnit.conj_frame_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:11:12.194665+00:00
-- url     : https://prove2.me/theorems/0e15822a-2b2d-5f61-8b61-1f7e358217d0
-- title:
--   Th KUTr Unit: conj frame unitary
-- statement:
--   The Th KUTr Unit construction uses the conj frame unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L12-L21

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_a4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrUnit
open Matrix

theorem GlobalTheory.ThKUTrUnit.conj_frame_unitary {n : ℕ} (A Jd X Q Qi : Matrix (Fin n) (Fin n) ℂ) (hQ : Q * Qi = 1)
    (h : Qᴴ * A * Q = Jd) (hX : Xᴴ * Jd * X = Jd) :
    (Q * X * Qi)ᴴ * A * (Q * X * Qi) = A := by sorry
