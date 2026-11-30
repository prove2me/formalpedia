-- Prove2me | Theorems.hex_18.hex_37.Thm_GlobalTheory_exists_pos_nat_smul_mem_of_fg_of_span_eq_top
-- name    : GlobalTheory.exists_pos_nat_smul_mem_of_fg_of_span_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:50.609628+00:00
-- url     : https://prove2.me/theorems/1837a0e8-b6bf-4dc1-a6ad-75ea72a03f05
-- title:
--   Global Theory: exists pos nat smul mem of fg of span eq top
-- statement:
--   The Global Theory construction uses the exists pos nat smul mem of fg of span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNatSmulMemOfFgAndSpanningLattice.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNatSmulMemOfFgAndSpanningLattice.lean#L8-L18

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_d8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenExists
import Definitions.hex_cb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfFgAndSpanningLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory

theorem GlobalTheory.exists_pos_nat_smul_mem_of_fg_of_span_eq_top :
    ∀ {E : Type} [Field E] [NumberField E] {r : ℕ} (Λ Λ' : Submodule (𝓞 E) (Fin r → E)),
      Λ'.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ →
        ∃ n : ℕ, 0 < n ∧ ∀ v ∈ Λ', (n : E) • v ∈ Λ := by sorry
