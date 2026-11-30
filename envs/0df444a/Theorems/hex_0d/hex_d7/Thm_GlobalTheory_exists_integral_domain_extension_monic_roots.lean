-- Prove2me | Theorems.hex_0d.hex_d7.Thm_GlobalTheory_exists_integral_domain_extension_monic_roots
-- name    : GlobalTheory.exists_integral_domain_extension_monic_roots
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:50.645365+00:00
-- url     : https://prove2.me/theorems/0dd714d1-7a12-4bef-8a25-0cdd3b1af17a
-- title:
--   Global Theory: exists integral domain extension monic roots
-- statement:
--   The Global Theory construction uses the exists integral domain extension monic roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralDomainExtensionWithMonicRoots.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralDomainExtensionWithMonicRoots.lean#L6-L48

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralDomainExtensionWithMonicRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.exists_integral_domain_extension_monic_roots :
    ∀ (D : Type) [CommRing D] [IsDomain D], ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C),
      IsDomain C ∧ Algebra.IsIntegral D C ∧ Function.Injective (algebraMap D C) ∧
      (∀ f : C[X], f.Monic → 0 < f.natDegree → ∃ y : C, f.eval y = 0) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (h : D →+* K), Function.Injective h →
        ∃ e : C →+* K, Function.Injective e ∧ e.comp (algebraMap D C) = h := by sorry
