-- Prove2me | Theorems.hex_2c.hex_64.Thm_PositivityTheory_ThKF_inv_rel
-- name    : PositivityTheory.ThKF.inv_rel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:38.751337+00:00
-- url     : https://prove2.me/theorems/2c64cf5c-d3f1-5af8-afb4-93f5adb9e3f9
-- title:
--   Th KF: inv rel
-- statement:
--   The Th KF construction uses the inv rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CommuteConj.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CommuteConj.lean#L48-L51

import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Definitions.hex_48.hex_38.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CountableCompactOpen
import Definitions.hex_a1.hex_9e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CommuteConj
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

theorem PositivityTheory.ThKF.inv_rel {G M : Type} [Group G] [Monoid M] (φ : G →* M) {g : G} {t t₂ : M} (h : φ g * t₂ = t * φ g) :
    φ g⁻¹ * t = t₂ * φ g⁻¹ := by sorry
