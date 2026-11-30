-- Prove2me | Theorems.hex_40.hex_09.Thm_GlobalTheory_MonoGen_exists_adjoin_eq_top_padicInt
-- name    : GlobalTheory.MonoGen.exists_adjoin_eq_top_padicInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:06:30.501421+00:00
-- url     : https://prove2.me/theorems/40093e8b-8be2-48f3-a9b0-05d40908d23c
-- title:
--   Mono Gen: exists adjoin eq top padic Int
-- statement:
--   The Mono Gen construction uses the exists adjoin eq top padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdjoinEqTopPadicInt.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdjoinEqTopPadicInt.lean#L8-L18

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_4c.hex_56.Def_Formalism_LocalToGlobal_ProjectiveLattices_AvMono
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjoinEqTopPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.MonoGen

theorem GlobalTheory.MonoGen.exists_adjoin_eq_top_padicInt : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ]
    [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ],
    ∃ α : Λ, Algebra.adjoin ℤ_[p] {α} = ⊤ := by sorry
