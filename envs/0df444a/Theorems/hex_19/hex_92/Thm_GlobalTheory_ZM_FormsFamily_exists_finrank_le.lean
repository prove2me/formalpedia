-- Prove2me | Theorems.hex_19.hex_92.Thm_GlobalTheory_ZM_FormsFamily_exists_finrank_le
-- name    : GlobalTheory.ZM.FormsFamily.exists_finrank_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:09:56.37679+00:00
-- url     : https://prove2.me/theorems/1992d7a1-79a5-50cd-9550-0f23b9bf7a61
-- title:
--   Forms Family: exists finrank le
-- statement:
--   The Forms Family construction uses the exists finrank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L202-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L202-L212

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]

theorem GlobalTheory.ZM.FormsFamily.exists_finrank_le (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (K : Type) [Field K] [Algebra R K] :
    ∃ f : R, algebraMap R K f ≠ 0 ∧ ∀ (L : Type) [Field L] [Algebra R L], algebraMap R L f ≠ 0 →
      finrank L (L ⊗[R] M) ≤ finrank K (K ⊗[R] M) := by sorry
