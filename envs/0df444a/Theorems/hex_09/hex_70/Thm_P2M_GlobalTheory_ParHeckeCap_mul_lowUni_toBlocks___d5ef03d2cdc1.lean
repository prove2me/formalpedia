-- Prove2me | Theorems.hex_09.hex_70.Thm_P2M_GlobalTheory_ParHeckeCap_mul_lowUni_toBlocks___d5ef03d2cdc1
-- name    : P2M_GlobalTheory_ParHeckeCap_mul_lowUni_toBlocks___d5ef03d2cdc1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:46.396907+00:00
-- url     : https://prove2.me/theorems/09700fed-53cc-5fbe-9b2a-d6bf32adcf08
-- title:
--   P2 M Global Theory Par Hecke Cap mul low Uni to Blocks   d5ef03d2cdc1: P2 M Global Theory Par Hecke Cap mul low Uni to Blocks   d5ef03d2cdc1
-- statement:
--   The P2 M Global Theory Par Hecke Cap mul low Uni to Blocks   d5ef03d2cdc1 construction uses the P2 M Global Theory Par Hecke Cap mul low Uni to Blocks   d5ef03d2cdc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricDoubleCosetValuation.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricDoubleCosetValuation.lean#L40-L44

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_5f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricDoubleCosetValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeCap

theorem P2M_GlobalTheory_ParHeckeCap_mul_lowUni_toBlocks___d5ef03d2cdc1 {k : Type} [Field k] {A D : Type} [Fintype A] [DecidableEq A] [Fintype D]
    [DecidableEq D] (X : Matrix D A k) (M : Matrix (A ⊕ D) (A ⊕ D) k) :
    (M * fromBlocks 1 0 X 1).toBlocks₂₁ = M.toBlocks₂₁ + M.toBlocks₂₂ * X := by sorry

alias «GlobalTheory».«ParHeckeCap».«mul_lowUni_toBlocks₂₁» := P2M_GlobalTheory_ParHeckeCap_mul_lowUni_toBlocks___d5ef03d2cdc1
