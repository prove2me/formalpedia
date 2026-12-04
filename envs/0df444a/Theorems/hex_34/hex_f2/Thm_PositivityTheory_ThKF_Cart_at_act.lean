-- Prove2me | Theorems.hex_34.hex_f2.Thm_PositivityTheory_ThKF_Cart_at_act
-- name    : PositivityTheory.ThKF.Cart.at_act
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:41:02.54635+00:00
-- url     : https://prove2.me/theorems/34f205d6-c5a1-54cd-872e-a5b245fbf54a
-- title:
--   Cart: at act
-- statement:
--   The Cart construction uses the at act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/Cartan.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/Cartan.lean#L22-L24

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_db.hex_9a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Cartan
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
open GlobalTheory.RealLift
open PositivityTheory.ThKF.Cart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem PositivityTheory.ThKF.Cart.at_act {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evI F) u) (a : Matrix (Fin n) (Fin n) (AE F E))
    (b : Matrix (Fin d) (Fin d) (AE F E)) : At (evI F) (a * u * bᵀ) := by sorry
