-- Prove2me | Theorems.hex_18.hex_b8.Thm_GlobalTheory_PtEx_mem_spanX_of_perp
-- name    : GlobalTheory.PtEx.mem_spanX_of_perp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:21:56.751621+00:00
-- url     : https://prove2.me/theorems/18b83cbd-e9c0-5249-8e45-dc1db068dce0
-- title:
--   Pt Ex: mem span X of perp
-- statement:
--   The Pt Ex construction uses the mem span X of perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L175-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L175-L195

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

theorem GlobalTheory.PtEx.mem_spanX_of_perp (hZ : Z.det ≠ 0) (hA : IsStrict A) (h : cT σ A * Z + Z * A' = 0)
    {x : Fin n → E} (hx : x ∈ perpX σ J P) {c c' : Fin (r + 1) → E}
    (e : TF r T *ᵥ c + Z *ᵥ c' = (cT σ P * J) *ᵥ x) :
    P *ᵥ (A *ᵥ c) + P' *ᵥ (A' *ᵥ c') ∈ spanX P := by sorry
