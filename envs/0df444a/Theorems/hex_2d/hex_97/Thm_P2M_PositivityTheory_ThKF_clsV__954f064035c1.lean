-- Prove2me | Theorems.hex_2d.hex_97.Thm_P2M_PositivityTheory_ThKF_clsV__954f064035c1
-- name    : P2M_PositivityTheory_ThKF_clsV__954f064035c1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:30:02.200484+00:00
-- url     : https://prove2.me/theorems/2d97c950-7a30-5ebd-a455-6209937101c6
-- title:
--   P2 M Positivity Theory Th KF cls V  954f064035c1: P2 M Positivity Theory Th KF cls V  954f064035c1
-- statement:
--   The P2 M Positivity Theory Th KF cls V  954f064035c1 construction uses the P2 M Positivity Theory Th KF cls V  954f064035c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/Kills0Of.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/Kills0Of.lean#L33-L43

import Definitions.hex_84.hex_64.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UpdSelf
import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_3c.hex_90.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Kills0Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem P2M_PositivityTheory_ThKF_clsV__954f064035c1 (hD : KDecay) (hK : KCoinv) (hc : SoCont) (hC : ICont) (hS : SqInt) (m : IsMatched B G X om om' R Rf) :
    Cls B G.M' om' (G.M'.So B.ψ B.τ₁) := by sorry

alias «PositivityTheory».«ThKF».«clsV'» := P2M_PositivityTheory_ThKF_clsV__954f064035c1
