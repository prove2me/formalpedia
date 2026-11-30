-- Prove2me | Theorems.hex_04.hex_bb.Thm_GlobalTheory_ArithIndex_isUStab_conj
-- name    : GlobalTheory.ArithIndex.isUStab_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:01.355195+00:00
-- url     : https://prove2.me/theorems/04bb52fe-3bb6-4d19-8bfc-a6f5249820ce
-- title:
--   Arith Index: is UStab conj
-- statement:
--   The Arith Index construction uses the is UStab conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjIsometryFlagDomainGroupNeZero.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjIsometryFlagDomainGroupNeZero.lean#L54-L68

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_8b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfFgAndSpanningLatticeStatement
import Definitions.hex_34.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRelIndexStabilizerCommensurableLattiStatement
import Definitions.hex_e4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjIsometryFlagDomainGroupNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.ArithIndex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ArithIndex.isUStab_conj (X₂ X : Data E r) (δ : GL (Fin r) E) (hG : X₂.Gm = X.Gm)
    (hδ : ∀ v w, herm X₂.Gm ((δ : Matrix (Fin r) (Fin r) E).mulVec v)
      ((δ : Matrix (Fin r) (Fin r) E).mulVec w) = herm X₂.Gm v w)
    {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ)
    (hK : ∀ x, x ∈ X₂.Λ.map (moveLin δ) ↔
      (γ : Matrix (Fin r) (Fin r) E).mulVec x ∈ X₂.Λ.map (moveLin δ)) :
    IsUStab X₂.Gm X₂.Λ (δ⁻¹ * γ * δ) := by sorry
