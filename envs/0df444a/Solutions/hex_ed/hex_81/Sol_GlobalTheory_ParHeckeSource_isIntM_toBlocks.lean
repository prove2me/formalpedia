-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.isIntM_toBlocks
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:10:48.749738+00:00
-- url     : https://prove2.me/submissions/de15405e-bd67-4298-9709-479162a748a2

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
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
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]
theorem solution {a b c d : Type} {M : Matrix (a ⊕ b) (c ⊕ d) k} (h : IsIntM M) :
    IsIntM M.toBlocks₁₁ ∧ IsIntM M.toBlocks₁₂ ∧ IsIntM M.toBlocks₂₁ ∧ IsIntM M.toBlocks₂₂ := by
  exact ⟨fun i j => h _ _, fun i j => h _ _, fun i j => h _ _, fun i j => h _ _⟩
