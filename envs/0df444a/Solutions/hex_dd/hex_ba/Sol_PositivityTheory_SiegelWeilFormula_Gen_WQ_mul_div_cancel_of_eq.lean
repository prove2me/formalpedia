-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gen.WQ.mul_div_cancel_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:06:44.382405+00:00
-- url     : https://prove2.me/submissions/067b84c5-c12d-499d-8b85-25b6731acb5c

import Definitions.hex_07.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_LamTendsto
import Definitions.hex_77.hex_59.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_MulDivCancelOfEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WQ
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped TensorProduct Matrix Topology Classical
namespace PositivityTheory.SiegelWeilFormula.Gen.WQ
theorem _root_.solution (x y D : ℂ) (hD : D ≠ 0) (hy : y = D) : x * y / D = x := by
  subst hy; field_simp
end PositivityTheory.SiegelWeilFormula.Gen.WQ
