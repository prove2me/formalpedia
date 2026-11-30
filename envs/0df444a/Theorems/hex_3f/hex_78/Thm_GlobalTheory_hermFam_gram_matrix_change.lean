-- Prove2me | Theorems.hex_3f.hex_78.Thm_GlobalTheory_hermFam_gram_matrix_change
-- name    : GlobalTheory.hermFam_gram_matrix_change
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:27:35.267106+00:00
-- url     : https://prove2.me/theorems/3f78ba5b-1cc1-4c86-8b10-8dd6f9c4da53
-- title:
--   Global Theory: herm Fam gram matrix change
-- statement:
--   The Global Theory construction uses the herm Fam gram matrix change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L30-L39

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped Matrix
open GlobalTheory
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.hermFam_gram_matrix_change (h : HermFam K V) (σ : K →+* ℂ) {n : ℕ} (e : Fin n → V)
    (P : Matrix (Fin n) (Fin n) K) :
    h.gram σ (fun j => ∑ k, P k j • e k) = (P.map σ)ᴴ * h.gram σ e * P.map σ := by sorry
