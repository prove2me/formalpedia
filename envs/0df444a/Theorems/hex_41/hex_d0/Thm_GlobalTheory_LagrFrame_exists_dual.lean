-- Prove2me | Theorems.hex_41.hex_d0.Thm_GlobalTheory_LagrFrame_exists_dual
-- name    : GlobalTheory.LagrFrame.exists_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:42:17.902582+00:00
-- url     : https://prove2.me/theorems/41d03609-d0b6-4be8-9902-b956841892fa
-- title:
--   Lagr Frame: exists dual
-- statement:
--   The Lagr Frame construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L141-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L141-L170

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]

theorem GlobalTheory.LagrFrame.exists_dual {n : ℕ} (f : Fin n → (κ → k) × (κ → k)) (hf : LinearIndependent k f)
    (hfi : Iso f) :
    ∃ e : Fin n → (κ → k) × (κ → k), (∀ i j, form (e i) (e j) = 0) ∧
      (∀ i j, form (e i) (f j) = if i = j then 1 else 0) := by sorry
