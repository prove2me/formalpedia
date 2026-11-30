-- Prove2me | Theorems.hex_38.hex_fe.Thm_P2M_GlobalTheory_CompanionTheory_RswCellInv_mk_inv_rp__1aba292a103d
-- name    : P2M_GlobalTheory_CompanionTheory_RswCellInv_mk_inv_rp__1aba292a103d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:35:43.608106+00:00
-- url     : https://prove2.me/theorems/38fe2cbb-9f4c-49e5-a1e3-c79829861de7
-- title:
--   P2 M Global Theory Companion Theory Rsw Cell Inv mk inv rp  1aba292a103d: P2 M Global Theory Companion Theory Rsw Cell Inv mk inv rp  1aba292a103d
-- statement:
--   The P2 M Global Theory Companion Theory Rsw Cell Inv mk inv rp  1aba292a103d construction uses the P2 M Global Theory Companion Theory Rsw Cell Inv mk inv rp  1aba292a103d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulQuot.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulQuot.lean#L20-L21

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
import Definitions.hex_0c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSmulQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswCellInv
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G] [TopologicalSpace G]

theorem P2M_GlobalTheory_CompanionTheory_RswCellInv_mk_inv_rp__1aba292a103d {P : Subgroup G} (q : G ⧸ P) : (QuotientGroup.mk (rp q)⁻¹ : G ⧸ P) = q := by sorry

alias «GlobalTheory».«CompanionTheory».«RswCellInv».«mk_inv_rp'» := P2M_GlobalTheory_CompanionTheory_RswCellInv_mk_inv_rp__1aba292a103d
