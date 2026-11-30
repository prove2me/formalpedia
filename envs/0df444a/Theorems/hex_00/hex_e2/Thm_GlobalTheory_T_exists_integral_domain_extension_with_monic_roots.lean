-- Prove2me | Theorems.hex_00.hex_e2.Thm_GlobalTheory_T_exists_integral_domain_extension_with_monic_roots
-- name    : GlobalTheory.T.exists_integral_domain_extension_with_monic_roots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:24.397137+00:00
-- url     : https://prove2.me/theorems/00e213dc-be9b-4a81-8d20-01ce45b789a2
-- title:
--   T: exists integral domain extension with monic roots
-- statement:
--   The T construction uses the exists integral domain extension with monic roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralDomainExtensionWithMonicRootsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralDomainExtensionWithMonicRootsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralDomainExtensionWithMonicRoots
import Mathlib
import Definitions.hex_b7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralDomainExtensionWithMonicRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_integral_domain_extension_with_monic_roots : ∀ (D : Type) [CommRing D] [IsDomain D], ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C), IsDomain C ∧ Algebra.IsIntegral D C ∧ Function.Injective (algebraMap D C) ∧ (∀ f : C[X], f.Monic → 0 < f.natDegree → ∃ y : C, f.eval y = 0) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (h : D →+* K), Function.Injective h → ∃ e : C →+* K, Function.Injective e ∧ e.comp (algebraMap D C) = h := by sorry
