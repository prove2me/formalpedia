-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.GReal.realWhit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:31:40.011593+00:00
-- url     : https://prove2.me/submissions/9b6580c2-04fd-4be8-870d-423168aaabf6

import Definitions.hex_ba.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_GramPreimageBox
import Definitions.hex_e5.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsSchwartzPolyGauss
import Definitions.hex_57.hex_f9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsBumpFourier
import Definitions.hex_46.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_EqOfBox
import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_ac.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_CpowProdOfReal
import Theorems.hex_cc.hex_0e.Thm_PositivityTheory_SiegelWeilFormula_GReal_realWhitAll_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.GReal
theorem _root_.solution (hWR : WR.WRSt) : RealWhit := by
  intro F E _ _ _ _ _ σ hCM M J hJ n _ ψ hψ ι _ θ l hP ε fr hfr g P μ ν hμ hν
  exact realWhitAll_of hWR F E σ hCM M J hJ n ψ hψ ι θ l hP ε fr hfr g P μ ν hμ hν
end PositivityTheory.SiegelWeilFormula.GReal
