-- Prove2me | Theorems.hex_1e.hex_d8.Thm_PositivityTheory_ThKEnd_Cusp_wh_right
-- name    : PositivityTheory.ThKEnd.Cusp.wh_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:18:25.663327+00:00
-- url     : https://prove2.me/theorems/1ed831de-41c8-5b60-a07d-63c7eda35ea8
-- title:
--   Cusp: wh right
-- statement:
--   The Cusp construction uses the wh right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/CuspOfLineOfKeys.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/CuspOfLineOfKeys.lean#L49-L52

import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvLine
import Definitions.hex_df.hex_82.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KillCoef
import Definitions.hex_4d.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_AeFacts
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_57.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_CuspOfLineOfKeys
import Theorems.hex_7d.hex_7f.Thm_PositivityTheory_Member_ZakTransform_Z_lev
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKEnd.Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d j : ℕ}
  {W : Spc F E d} {u u' : Matrix (Fin d) (Fin j) E}
open GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic
open scoped MatrixGroups
open PositivityTheory.ThKG
variable (C : Ctx σ W) (h : Fr (σ : E →+* E) W.J u u') {ct : (UA σ W.J → ℂ) → UA σ W.J → ℂ} (H : IsCt (colSp u) ct)
  {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ)
include H

theorem PositivityTheory.ThKEnd.Cusp.wh_right (f : UA σ W.J → ℂ) (g : GA E j) (x) :
    wh C h ct ψ (fun z => f (z * (lev h (th C j g) * x))) = whit ψ (j - 1) (fun g => ct f (lev h (th C j g) * x)) g := by sorry
