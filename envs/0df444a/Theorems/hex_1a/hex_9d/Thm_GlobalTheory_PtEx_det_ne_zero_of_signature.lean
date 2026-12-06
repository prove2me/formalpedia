-- Prove2me | Theorems.hex_1a.hex_9d.Thm_GlobalTheory_PtEx_det_ne_zero_of_signature
-- name    : GlobalTheory.PtEx.det_ne_zero_of_signature
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:20:49.587981+00:00
-- url     : https://prove2.me/theorems/1a9dd5cc-5070-5ea6-93cc-6d348f0b38bc
-- title:
--   Pt Ex: det ne zero of signature
-- statement:
--   The Pt Ex construction uses the det ne zero of signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L445-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L445-L457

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
open scoped ComplexOrder
variable {n r p : ℕ}
variable {σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {T T' : E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {τ : E →+* ℂ}

theorem GlobalTheory.PtEx.det_ne_zero_of_signature (hτ : ∀ x, τ (σ x) = starRingEnd ℂ (τ x)) (hJ : cT σ J = J)
    (hs : Formalism.UG.HasSignature (J.map τ) p (r + 1)) (hT : 0 ≤ τ T) (hT' : 0 ≤ τ T') (hP : IsFrame σ J T P)
    (hP' : IsFrame σ J T' P') (hG : Gq σ T T' (pairM σ J P' P) ≠ 0) : (pairM σ J P' P).det ≠ 0 := by sorry
