-- Prove2me | Theorems.hex_2c.hex_f7.Thm_GlobalTheory_EntryBridge_relIndex_ne_of_map
-- name    : GlobalTheory.EntryBridge.relIndex_ne_of_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:43:44.318135+00:00
-- url     : https://prove2.me/theorems/2cf754ee-42ea-5ced-9b62-5d756f312b07
-- title:
--   Entry Bridge: rel Index ne of map
-- statement:
--   The Entry Bridge construction uses the rel Index ne of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IdentityCosetEntryProportionalColumnDatum.lean#L128-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IdentityCosetEntryProportionalColumnDatum.lean#L128-L136

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_93.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberFieldStatement
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_60.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdentityCosetEntryProportionalColumnDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EntryBridge

theorem GlobalTheory.EntryBridge.relIndex_ne_of_map {G : Type} [Group G] (H K : Subgroup G) {F : Type} [Finite F] (f : G → F)
    (h : ∀ x ∈ K, ∀ y ∈ K, f x = f y → x⁻¹ * y ∈ H) : H.relIndex K ≠ 0 := by sorry
