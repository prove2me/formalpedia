-- Prove2me | Theorems.hex_39.hex_41.Thm_GlobalTheory_LKLoc_isOpen_Kint
-- name    : GlobalTheory.LKLoc.isOpen_Kint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:29.515752+00:00
-- url     : https://prove2.me/theorems/39416bb4-ba91-5ba1-ba74-60b7a8b56e09
-- title:
--   LKLoc: is Open Kint
-- statement:
--   The LKLoc construction uses the is Open Kint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKintIff.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKintIff.lean#L48-L64

import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
open GlobalTheory GlobalTheory.LKLoc
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GlobalTheory.LKLoc.isOpen_Kint : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ),
    IsOpen (Kint p K n r : Set (GL (Fin n) (Kn p K r))) := by sorry
