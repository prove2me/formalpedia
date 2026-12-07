-- Prove2me | Theorems.hex_26.hex_6e.Thm_PositivityTheory_ThKCT_genSmall_of
-- name    : PositivityTheory.ThKCT.genSmall_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:59:09.385435+00:00
-- url     : https://prove2.me/theorems/266e9275-30e2-5ba1-adcd-90ca50e9b943
-- title:
--   Th KCT: gen Small of
-- statement:
--   The Th KCT construction uses the gen Small of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/GenSmallOf.lean#L18-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/GenSmallOf.lean#L18-L128

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_d8.hex_c5.Def_Development_WeilBound_ThetaLifts_SmallCones_IsoActFree
import Definitions.hex_58.hex_d8.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeAB
import Definitions.hex_2c.hex_c2.Def_Development_WeilBound_ThetaLifts_SmallCones_GenAnisoOf
import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
import Definitions.hex_d0.hex_77.Def_Development_WeilBound_ThetaLifts_SmallCones_GenSmallOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKCT.genSmall_of (hK : CTKernel) (hF : CTFub) (hCB : ConeB) (h2 : TwoExp) (hM : MixAB) (hMW : MixW) (hC : EvCone) (hWi : Witt)
    (hD : StabDec) (hU : UnipEx) (hTB : ThetaBasic) (hG : GrpTop) (hE : EpsOf) (hSD : SoDecay) (hV : FinVolU) (hSF : SoFin)
    (hSt : SoStab) (hZ : SoZeroA') (hSe : SoEv) : GenSmall := by sorry
