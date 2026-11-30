-- Prove2me | Theorems.hex_42.hex_e1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MomentCombSplitting_ne_zero_of_coprime
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.ne_zero_of_coprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:51.084128+00:00
-- url     : https://prove2.me/theorems/42e1e342-01ea-5c66-b05a-d9e35e57a4fc
-- title:
--   Moment Comb Splitting: ne zero of coprime
-- statement:
--   The Moment Comb Splitting construction uses the ne zero of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L115-L117

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting

theorem GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.ne_zero_of_coprime {p N₀ : ℕ} [hp : Fact p.Prime] (h : Nat.Coprime N₀ p) : N₀ ≠ 0 := by sorry
