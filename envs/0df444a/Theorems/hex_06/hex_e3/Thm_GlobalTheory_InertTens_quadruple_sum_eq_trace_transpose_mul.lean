-- Prove2me | Theorems.hex_06.hex_e3.Thm_GlobalTheory_InertTens_quadruple_sum_eq_trace_transpose_mul
-- name    : GlobalTheory.InertTens.quadruple_sum_eq_trace_transpose_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:30.340356+00:00
-- url     : https://prove2.me/theorems/06e3cf3c-f752-50d9-a38b-4ddfab8257d7
-- title:
--   Inert Tens: quadruple sum eq trace transpose mul
-- statement:
--   The Inert Tens construction uses the quadruple sum eq trace transpose mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorHermitianFormInertPointEqLocalForm.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorHermitianFormInertPointEqLocalForm.lean#L10-L20

import Mathlib
import Definitions.hex_81.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InclRMulPtAt
import Definitions.hex_2e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorHermitianFormInertPointEqLocalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.InertCoord
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertTens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertTens.quadruple_sum_eq_trace_transpose_mul {L : Type} [CommRing L] {m n : ℕ} (P : Matrix (Fin m) (Fin n) L) (J : Matrix (Fin m) (Fin m) L)
    (K : Matrix (Fin n) (Fin n) L) (Q : Matrix (Fin m) (Fin n) L) :
    ∑ i, ∑ j, ∑ k, ∑ l, P i j * J i k * K j l * Q k l = (Pᵀ * J * Q * Kᵀ).trace := by sorry
