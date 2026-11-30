-- Prove2me | Theorems.hex_31.hex_eb.Thm_GlobalTheory_GenEigIdem_quotAlgHom_mk_eq_zero
-- name    : GlobalTheory.GenEigIdem.quotAlgHom_mk_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:38:57.705667+00:00
-- url     : https://prove2.me/theorems/31eb289d-5e47-419e-9ab3-9ec2b9c41293
-- title:
--   Gen Eig Idem: quot Alg Hom mk eq zero
-- statement:
--   The Gen Eig Idem construction uses the quot Alg Hom mk eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsJointGenEigenspaceIdempotentPoly.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsJointGenEigenspaceIdempotentPoly.lean#L40-L42

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_49.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJointGenEigenspaceIdempotentPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.GenEigIdem
open Polynomial Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem GlobalTheory.GenEigIdem.quotAlgHom_mk_eq_zero (Z B : Submodule K V) (f : stabAlg Z B) (z : Z) :
    quotAlgHom Z B f (Submodule.Quotient.mk z) = 0 ↔ (f : Module.End K V) z ∈ B := by sorry
