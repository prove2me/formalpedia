-- Prove2me | Theorems.hex_0a.hex_20.Thm_PositivityTheory_ThKEnd_Grp_exists_ins
-- name    : PositivityTheory.ThKEnd.Grp.exists_ins
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:12.947912+00:00
-- url     : https://prove2.me/theorems/0a20eba9-ab74-5ae3-ab18-218191b91163
-- title:
--   Grp: exists ins
-- statement:
--   The Grp construction uses the exists ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/TendstoIndMul.lean#L200-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/TendstoIndMul.lean#L200-L241

import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_68.hex_80.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_TendstoIndMul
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : ℕ} {J : Matrix (Fin d) (Fin d) E}

theorem PositivityTheory.ThKEnd.Grp.exists_ins {ι : Type} [DecidableEq ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (T : Finset ι) (v : ι)
    (s : ∀ i, Y i) (Op : Module.End ℂ (Y v)) :
    ∃ e : (PiTensorProduct ℂ fun u : T => Y u) →ₗ[ℂ] PiTensorProduct ℂ fun u : (insert v T : Finset ι) => Y u,
      ∀ y : ∀ i, Y i, (∀ i ∉ T, y i = s i) → e (PiTensorProduct.tprod ℂ fun u : T => y u) =
        PiTensorProduct.tprod ℂ fun u : (insert v T : Finset ι) => Function.update y v (Op (y v)) u := by sorry
