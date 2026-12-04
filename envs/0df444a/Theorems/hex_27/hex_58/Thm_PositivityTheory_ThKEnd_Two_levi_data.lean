-- Prove2me | Theorems.hex_27.hex_58.Thm_PositivityTheory_ThKEnd_Two_levi_data
-- name    : PositivityTheory.ThKEnd.Two.levi_data
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:56.645609+00:00
-- url     : https://prove2.me/theorems/27587af9-2d50-5011-83c3-c0d1537753ee
-- title:
--   Two: levi data
-- statement:
--   The Two construction uses the levi data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StabClosed.lean#L122-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StabClosed.lean#L122-L163

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_e0.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StageSub
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Theorems.hex_fb.hex_f6.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_stab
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
variable (h : IsCMExt F E σ) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (hH : IsPlane σ H W W₁)
include h hJ hH

theorem PositivityTheory.ThKEnd.Two.levi_data : ∃ (lev : UA σ W₁.J →* UA σ W.J) (ρ : stab σ W H.x →* UA σ W₁.J), Continuous lev ∧ Continuous ρ ∧
    (∀ y, IsLevi H 1 y (lev y)) ∧ (∀ y ∈ ratU σ W₁.J, lev y ∈ ratU σ W.J) ∧ (∀ u, u.1 ∈ ratU σ W.J → ρ u ∈ ratU σ W₁.J) ∧
    ∀ u z, ∃ a : AE F E, mat u.1 *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (mat (ρ u) *ᵥ z) + a • incV F H.x := by sorry
