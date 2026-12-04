-- Prove2me | Theorems.hex_28.hex_d6.Thm_P2M_GlobalTheory_ParHeckeCap_toBlocks___mul_mul_cf9805ee7a17
-- name    : P2M_GlobalTheory_ParHeckeCap_toBlocks___mul_mul_cf9805ee7a17
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:25.076526+00:00
-- url     : https://prove2.me/theorems/28d6f364-18a9-598e-9794-63337c92f654
-- title:
--   P2 M Global Theory Par Hecke Cap to Blocks   mul mul cf9805ee7a17: P2 M Global Theory Par Hecke Cap to Blocks   mul mul cf9805ee7a17
-- statement:
--   The P2 M Global Theory Par Hecke Cap to Blocks   mul mul cf9805ee7a17 construction uses the P2 M Global Theory Par Hecke Cap to Blocks   mul mul cf9805ee7a17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricDoubleCosetValuation.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricDoubleCosetValuation.lean#L28-L32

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

theorem P2M_GlobalTheory_ParHeckeCap_toBlocks___mul_mul_cf9805ee7a17 {k : Type} [Field k] {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (P E Q : Matrix (A ⊕ D) (A ⊕ D) k) (hP : P.toBlocks₂₁ = 0) (hE : E.toBlocks₂₁ = 0)
    (hQ : Q.toBlocks₂₁ = 0) : (P * E * Q).toBlocks₂₁ = 0 := by sorry

alias «GlobalTheory».«ParHeckeCap».«toBlocks₂₁_mul_mul» := P2M_GlobalTheory_ParHeckeCap_toBlocks___mul_mul_cf9805ee7a17
