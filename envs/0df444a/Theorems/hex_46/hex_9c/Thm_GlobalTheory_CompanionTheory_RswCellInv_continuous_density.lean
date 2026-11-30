-- Prove2me | Theorems.hex_46.hex_9c.Thm_GlobalTheory_CompanionTheory_RswCellInv_continuous_density
-- name    : GlobalTheory.CompanionTheory.RswCellInv.continuous_density
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:35:43.39274+00:00
-- url     : https://prove2.me/theorems/469c025f-73eb-5fdd-a547-a27be134b019
-- title:
--   Rsw Cell Inv: continuous density
-- statement:
--   The Rsw Cell Inv construction uses the continuous density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulQuot.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulQuot.lean#L72-L82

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
variable [IsTopologicalGroup G]

theorem GlobalTheory.CompanionTheory.RswCellInv.continuous_density {P : Subgroup G} {h : G → ℝ} {mu : (G → ℂ) → ℂ} (S : Setup P h mu) (x : G) :
    Continuous fun q : G ⧸ P => h (rp q * x) / h (rp q) := by sorry
