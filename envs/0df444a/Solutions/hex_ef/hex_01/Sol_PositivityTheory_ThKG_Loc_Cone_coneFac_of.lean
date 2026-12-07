-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.coneFac_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:20.93556+00:00
-- url     : https://prove2.me/submissions/7c8042c5-9fd5-4436-912e-6fd50c2cf501

import Definitions.hex_37.hex_10.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_VacShiftOf
import Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ConeFacOf
import Theorems.hex_bf.hex_3c.Thm_PositivityTheory_ThKG_Loc_Cone_coneFac_all
import Theorems.hex_ab.hex_5f.Thm_PositivityTheory_ThKG_Loc_Cone_measEx_of
import Theorems.hex_76.hex_9a.Thm_PositivityTheory_ThKG_Loc_Cone_vacFixX_of
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (hA : ActsEx) (hSt : StabEx) (hO : ArchOp) (hU : ArchUniq) (hPS : PositivityTheory.Mix.PureSt) (hAr : ArchCone) :
    MeasEx ∧ PositivityTheory.ThKEnd.Comp.ConeIntegralFactorisation ∧ ConeFacA ∧ ConeFacB :=
  ⟨measEx_of hSt, coneFac_all hA hSt hO hU hPS hAr (vacFixX_of hSt)⟩
end PositivityTheory.ThKG.Loc.Cone
