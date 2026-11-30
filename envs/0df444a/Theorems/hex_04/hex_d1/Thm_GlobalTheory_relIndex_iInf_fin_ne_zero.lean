-- Prove2me | Theorems.hex_04.hex_d1.Thm_GlobalTheory_relIndex_iInf_fin_ne_zero
-- name    : GlobalTheory.relIndex_iInf_fin_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:29.936414+00:00
-- url     : https://prove2.me/theorems/04d1fa93-cdce-5620-8930-ed03994a3e24
-- title:
--   Global Theory: rel Index i Inf fin ne zero
-- statement:
--   The Global Theory construction uses the rel Index i Inf fin ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableMapConjProdPi.lean#L6-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableMapConjProdPi.lean#L6-L15

import Mathlib
import Definitions.hex_4c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.relIndex_iInf_fin_ne_zero {G : Type} [Group G] {m : ℕ} (K : Fin m → Subgroup G)
    (L : Subgroup G) (h : ∀ i, (K i).relIndex L ≠ 0) : (⨅ i, K i).relIndex L ≠ 0 := by sorry
