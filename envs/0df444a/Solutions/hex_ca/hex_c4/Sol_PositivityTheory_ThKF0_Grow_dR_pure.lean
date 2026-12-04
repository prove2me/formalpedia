-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.dR_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:21:00.175418+00:00
-- url     : https://prove2.me/submissions/ba9b1d2c-756c-44e8-9efb-104981eff8be

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_5e.hex_95.Thm_PositivityTheory_ThKF0_Grow_hasDerivAt_pure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Grow
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (w : V F κ × V F κ) (f : SInf F κ) (g : (κ → Af F) → ℂ) :
    dR ψ w (pureA F f g) = pureA F (dS w f) g := funext fun x => (hasDerivAt_pure hψ w f g x).deriv
end PositivityTheory.ThKF0.Grow
