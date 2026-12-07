-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellDecomp.cell_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:58.741065+00:00
-- url     : https://prove2.me/submissions/bbc5da64-7a4f-4da0-9900-8ba359898d45

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_30.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PtMMapOfZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellDecomp
variable {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ}
namespace GlobalTheory.CompanionTheory.CellDecomp
theorem _root_.solution {e : R} {c d y : Matrix (Fin n) (Fin n) R} (h : (e • c) * y = e • d) :
    e • (c * -y + d * 1) = 0 := by
  rw [smul_add, mul_neg, smul_neg, mul_one, ← smul_mul_assoc, h, neg_add_cancel]
end GlobalTheory.CompanionTheory.CellDecomp
