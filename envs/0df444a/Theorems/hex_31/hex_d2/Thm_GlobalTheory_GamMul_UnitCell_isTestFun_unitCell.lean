-- Prove2me | Theorems.hex_31.hex_d2.Thm_GlobalTheory_GamMul_UnitCell_isTestFun_unitCell
-- name    : GlobalTheory.GamMul.UnitCell.isTestFun_unitCell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:43.412133+00:00
-- url     : https://prove2.me/theorems/31d21041-299d-40c6-9c05-7a8e5a3393a0
-- title:
--   Unit Cell: is Test Fun unit Cell
-- statement:
--   The Unit Cell construction uses the is Test Fun unit Cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralVanishesIwahori.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralVanishesIwahori.lean#L21-L25

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Definitions.hex_7b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompactStatement
import Definitions.hex_99.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallOpenCompactNormalStatement
import Definitions.hex_a0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralVanishesIwahori
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.UnitCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem GlobalTheory.GamMul.UnitCell.isTestFun_unitCell :
    IsTestFun (Set.indicator {g : GL (Fin m) k | ∃ u ∈ unipB k (Fin m), ∃ c ∈ KO k (Fin m), g = u * c}
      (fun _ => (1 : ℂ))) := by sorry
