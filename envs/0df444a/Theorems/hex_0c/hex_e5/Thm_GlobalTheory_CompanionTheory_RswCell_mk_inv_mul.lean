-- Prove2me | Theorems.hex_0c.hex_e5.Thm_GlobalTheory_CompanionTheory_RswCell_mk_inv_mul
-- name    : GlobalTheory.CompanionTheory.RswCell.mk_inv_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:44:37.875242+00:00
-- url     : https://prove2.me/theorems/0ce5f1ed-04e4-5ad6-b62d-e4a25cf9ebde
-- title:
--   Rsw Cell: mk inv mul
-- statement:
--   The Rsw Cell construction uses the mk inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousDivRp.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousDivRp.lean#L19-L22

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
import Definitions.hex_1f.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_RMKComplex
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDivRp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswCell
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.CompanionTheory.RswCell.mk_inv_mul {P : Subgroup G} {p : G} (hp : p ∈ P) (g : G) :
    (QuotientGroup.mk (p * g)⁻¹ : G ⧸ P) = QuotientGroup.mk g⁻¹ := by sorry
