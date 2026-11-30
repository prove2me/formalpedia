-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKeyTransfer.isOpen_omegaSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:57.114821+00:00
-- url     : https://prove2.me/submissions/e237f9eb-a9ee-41ff-a1ee-6e5e50ce761c

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
import Theorems.hex_8e.hex_bc.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_InfKA_isOpen_omega__0bdf6ae9539d
import Theorems.hex_70.hex_61.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_isOpen_omega__9ea460878a6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgKeyTransfer
theorem _root_.solution : IsOpen (OmegaSet n) := Ps1.isOpen_omega'
end GlobalTheory.CompanionTheory.RgKeyTransfer
