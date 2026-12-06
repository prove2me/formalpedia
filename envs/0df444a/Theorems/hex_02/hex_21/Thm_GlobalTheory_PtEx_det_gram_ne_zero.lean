-- Prove2me | Theorems.hex_02.hex_21.Thm_GlobalTheory_PtEx_det_gram_ne_zero
-- name    : GlobalTheory.PtEx.det_gram_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:20:47.835167+00:00
-- url     : https://prove2.me/theorems/02210c58-0f11-559e-92c6-f697f8e22b5d
-- title:
--   Pt Ex: det gram ne zero
-- statement:
--   The Pt Ex construction uses the det gram ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L141-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L141-L173

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}

theorem GlobalTheory.PtEx.det_gram_ne_zero (hZ : Z.det ≠ 0) (hG : Gq σ T T' Z ≠ 0) :
    (Matrix.fromBlocks (TF r T) Z (cT σ Z) (TF r T')).det ≠ 0 := by sorry
