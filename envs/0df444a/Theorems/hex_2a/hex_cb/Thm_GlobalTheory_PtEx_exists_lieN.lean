-- Prove2me | Theorems.hex_2a.hex_cb.Thm_GlobalTheory_PtEx_exists_lieN
-- name    : GlobalTheory.PtEx.exists_lieN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:21:10.188306+00:00
-- url     : https://prove2.me/theorems/2acba52e-2633-5a1e-8a7a-94f622165be5
-- title:
--   Pt Ex: exists lie N
-- statement:
--   The Pt Ex construction uses the exists lie N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L197-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L197-L260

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

theorem GlobalTheory.PtEx.exists_lieN (hσ : ∀ x, σ (σ x) = x) (hJ : cT σ J = J) (hP : IsFrame σ J T P) (hP' : IsFrame σ J T' P')
    (eZ : Z = pairM σ J P' P) (hZ : Z.det ≠ 0) (hG : Gq σ T T' Z ≠ 0)
    (hA : IsStrict A) (hA' : IsStrict A') (h : cT σ A * Z + Z * A' = 0) :
    ∃ Y, LieN σ J P Y A ∧ LieN σ J P' Y A' := by sorry
