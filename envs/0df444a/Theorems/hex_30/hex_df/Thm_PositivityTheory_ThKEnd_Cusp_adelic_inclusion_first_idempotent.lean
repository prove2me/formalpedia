-- Prove2me | Theorems.hex_30.hex_df.Thm_PositivityTheory_ThKEnd_Cusp_adelic_inclusion_first_idempotent
-- name    : PositivityTheory.ThKEnd.Cusp.adelic_inclusion_first_idempotent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:49:34.781257+00:00
-- url     : https://prove2.me/theorems/30df48b0-66bd-5b61-855d-22bb20948b09
-- title:
--   Cusp: adelic inclusion first idempotent
-- statement:
--   The Cusp construction uses the adelic inclusion first idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/AdelicInclusionThirdIdempotent.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/AdelicInclusionThirdIdempotent.lean#L37-L38

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_03.hex_5c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_FirstIdempotentAdjointThird
import Definitions.hex_d4.hex_ca.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_StageB
import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_8d.hex_b6.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AdelicInclusionThirdIdempotent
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKEnd.Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d j : ℕ}
  {W : Spc F E d} {u u' : Matrix (Fin d) (Fin j) E}

theorem PositivityTheory.ThKEnd.Cusp.adelic_inclusion_first_idempotent : incM F (e1 (σ : E →+* E) W.J u u') = e1 (cR σ) (incM F W.J) (incM F u) (incM F u') := by sorry
