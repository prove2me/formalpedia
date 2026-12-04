-- Prove2me | Theorems.hex_48.hex_0c.Thm_P2M_PositivityTheory_ThKF_I_add__24d229d0160d
-- name    : P2M_PositivityTheory_ThKF_I_add__24d229d0160d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:49:56.549483+00:00
-- url     : https://prove2.me/theorems/480cbddf-6e28-5624-bc17-86640cab6956
-- title:
--   P2 M Positivity Theory Th KF I add  24d229d0160d: P2 M Positivity Theory Th KF I add  24d229d0160d
-- statement:
--   The P2 M Positivity Theory Th KF I add  24d229d0160d construction uses the P2 M Positivity Theory Th KF I add  24d229d0160d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsBeta.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsBeta.lean#L100-L107

import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
import Definitions.hex_95.hex_79.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_AdmDef
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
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
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped ComplexConjugate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
variable {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem P2M_PositivityTheory_ThKF_I_add__24d229d0160d (hp : IsPair B M χX χW om r s r' s') {𝓒} (hc : Cls B M om 𝓒) {Φ Ψ : Fn F n d} (hΦ : Φ ∈ 𝓒) (hΨ : Ψ ∈ 𝓒) :
    M.I om (Φ + Ψ) = M.I om Φ + M.I om Ψ := by sorry

alias «PositivityTheory».«ThKF».«I_add'» := P2M_PositivityTheory_ThKF_I_add__24d229d0160d
