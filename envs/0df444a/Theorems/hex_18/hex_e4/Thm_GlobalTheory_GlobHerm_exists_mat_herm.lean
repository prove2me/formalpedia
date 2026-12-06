-- Prove2me | Theorems.hex_18.hex_e4.Thm_GlobalTheory_GlobHerm_exists_mat_herm
-- name    : GlobalTheory.GlobHerm.exists_mat_herm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:55:17.895925+00:00
-- url     : https://prove2.me/theorems/18e4271b-576a-5c4a-8e77-66f99b31cc8e
-- title:
--   Glob Herm: exists mat herm
-- statement:
--   The Glob Herm construction uses the exists mat herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixCharpolyPreservingHermitianFormCM.lean#L74-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixCharpolyPreservingHermitianFormCM.lean#L74-L164

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_b2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixCharpolyPreservingHermitianFormCM
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter Formalism.UG GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.GlobHerm

theorem GlobalTheory.GlobHerm.exists_mat_herm : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (P : E[X]), P ∈ Ell E n →
    ∃ C H : Matrix (Fin n) (Fin n) E, C.charpoly = P ∧ C.det ≠ 0 ∧ H.det ≠ 0 ∧
      cT (IsCMField.complexConj E).toRingEquiv.toRingHom H = H ∧
      cT (IsCMField.complexConj E).toRingEquiv.toRingHom C * H * C = H := by sorry
