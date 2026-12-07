-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.TC.chrW_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:35.958049+00:00
-- url     : https://prove2.me/submissions/cd0a5572-f727-4798-9c32-4841634b202d

import Definitions.hex_54.hex_88.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstMatch
import Definitions.hex_68.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstAn
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_8a.hex_11.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConst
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThKEst (GrpTop EpsOf FinVolU)
open PositivityTheory.ThKF (Unimod)
open PositivityTheory.KCo (SoSt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n' d : ℕ}
open GlobalTheory.ThK.Dbl.TC
namespace GlobalTheory.ThK.Dbl.TC
theorem _root_.solution {v : Pl F} (χ χ' : Chr F E) (t : E →ₐ[F] Fv F v) (x : (Fv F v)ˣ) : chrW (χ / χ') t x = chrW χ t x / chrW χ' t x :=
  map_div Circle.toUnits _ _
end GlobalTheory.ThK.Dbl.TC
