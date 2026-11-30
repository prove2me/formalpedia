-- Prove2me | Theorems.hex_07.hex_5e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_isCartan_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.isCartan_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:38:36.587624+00:00
-- url     : https://prove2.me/theorems/075ee115-d87c-5637-9fcd-548acde56a66
-- title:
--   Cartan Cosh Power: is Cartan iff
-- statement:
--   The Cartan Cosh Power construction uses the is Cartan iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L194-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CartanCoshPower.lean#L194-L196

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible

theorem GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.isCartan_iff {p q : ℕ} (g : UpqT p q) (B : Matrix (Fin p) (Fin q) ℂ) :
    IsCartan g B ↔ cartanB g = B := by sorry
