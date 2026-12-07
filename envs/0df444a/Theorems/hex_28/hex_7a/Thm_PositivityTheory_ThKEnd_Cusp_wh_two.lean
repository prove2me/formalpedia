-- Prove2me | Theorems.hex_28.hex_7a.Thm_PositivityTheory_ThKEnd_Cusp_wh_two
-- name    : PositivityTheory.ThKEnd.Cusp.wh_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:18:28.967709+00:00
-- url     : https://prove2.me/theorems/287a5aa5-dc36-503b-befa-99beae626d0c
-- title:
--   Cusp: wh two
-- statement:
--   The Cusp construction uses the wh two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/CuspOfLineOfKeys.lean#L90-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/CuspOfLineOfKeys.lean#L90-L153

import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvLine
import Definitions.hex_df.hex_82.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KillCoef
import Definitions.hex_4d.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_AeFacts
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_57.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_CuspOfLineOfKeys
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
include hψ
omit H hψ

theorem PositivityTheory.ThKEnd.Cusp.wh_two {u u' : Matrix (Fin d) (Fin 2) E} (h : Fr (σ : E →+* E) W.J u u') {ct : (UA σ W.J → ℂ) → UA σ W.J → ℂ}
    (H : IsCt (colSp u) ct) (hψ : StdPsi ψ) {f : UA σ W.J → ℂ} (hf : IsAut (W := W) f) (hm : Mod f)
    (h1 : Av σ W (colSp (fst u one_le_two)) f 0) {x₀} {V} (hV : V ∈ 𝓝 x₀) {b : ℕ → GL (Fin 2) (AE F E)} {y : ℕ → ℂ} (b0 : b 0 = 1)
    (b1 : ∀ i, Matrix.GeneralLinearGroup.det (b i) = 1) (hy : Tendsto (fun i => ‖y i‖) atTop atTop)
    (K : ∀ x ∈ V, ∃ c : ℂ, ∀ i, wh C h ct ψ (fun z => f (z * (lev h (b i) * x))) = c * y i) : wh C h ct ψ (fun z => f (z * x₀)) = 0 := by sorry
