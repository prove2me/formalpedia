-- Prove2me | Theorems.hex_27.hex_ec.Thm_P2M_GlobalTheory_HCCommF_toG_coe__e37fd77d4dc2
-- name    : P2M_GlobalTheory_HCCommF_toG_coe__e37fd77d4dc2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:59.091249+00:00
-- url     : https://prove2.me/theorems/27ec0070-91a3-4ddf-8bec-0efd9d239f2a
-- title:
--   P2 M Global Theory HCComm F to G coe  e37fd77d4dc2: P2 M Global Theory HCComm F to G coe  e37fd77d4dc2
-- statement:
--   The P2 M Global Theory HCComm F to G coe  e37fd77d4dc2 construction uses the P2 M Global Theory HCComm F to G coe  e37fd77d4dc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLComm.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLComm.lean#L72-L75

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCCommF
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem P2M_GlobalTheory_HCCommF_toG_coe__e37fd77d4dc2 {n : ℕ} (x : GL (Fin n) F) : toG (x : Matrix (Fin n) (Fin n) F) = x := by sorry

alias «GlobalTheory».«HCCommF».«toG_coe'» := P2M_GlobalTheory_HCCommF_toG_coe__e37fd77d4dc2
