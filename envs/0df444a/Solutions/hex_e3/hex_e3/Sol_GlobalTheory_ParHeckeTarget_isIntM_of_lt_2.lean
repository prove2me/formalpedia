-- Prove2me | solution 2 for GlobalTheory.ParHeckeTarget.isIntM_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:17:48.45583+00:00
-- url     : https://prove2.me/submissions/46aeed0a-9a59-4795-8a85-eedd08a7a4db

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Definitions.hex_65.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterParahoricCosetsEqSchurCount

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
open GlobalTheory GlobalTheory.ParHeckeTarget
open GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]
namespace GlobalTheory.ParHeckeTarget
theorem _root_.solution {m n : Type} {M : Matrix m n k} (h : ∀ i j, valuation k (M i j) < 1) : IsIntM M :=
  fun i j => (show valuation k (M i j) ≤ 1 from (h i j).le)
end GlobalTheory.ParHeckeTarget
