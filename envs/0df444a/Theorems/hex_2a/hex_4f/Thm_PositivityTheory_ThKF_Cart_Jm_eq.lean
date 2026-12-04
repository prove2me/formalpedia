-- Prove2me | Theorems.hex_2a.hex_4f.Thm_PositivityTheory_ThKF_Cart_Jm_eq
-- name    : PositivityTheory.ThKF.Cart.Jm_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:16.97271+00:00
-- url     : https://prove2.me/theorems/2a4fd8c0-339b-5c9a-876f-c15d02ea21db
-- title:
--   Cart: Jm eq
-- statement:
--   The Cart construction uses the Jm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean#L14-L16

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Theorems.hex_76.hex_2b.Thm_PositivityTheory_RL_Frame_Jm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Cart
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]

theorem PositivityTheory.ThKF.Cart.Jm_eq : Jm R S = Matrix.diagonal (Sum.elim (fun _ => (1 : ℂ)) fun _ => -1) := by sorry
