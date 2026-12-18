-- Prove2me | solution 1 for GlobalTheory.GSep.ExactSums.congMod_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T04:21:57.058783+00:00
-- url     : https://prove2.me/submissions/ea8f490d-59e4-4b32-9bbd-d59627797697

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemClassSumsValuesOfFunctions
import Definitions.hex_1f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelsSurjectiveHomLatticeModLevelStatement
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZeroStatement
import Definitions.hex_41.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTranslateEqTwistedSumsStatement
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemExactOfGeometricUniformisation
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.ExactSums
namespace GlobalTheory.GSep.ExactSums
theorem _root_.solution {X : Type} [AddCommGroup X] {s : ℕ} (N : ℕ) (a b : Fin s → X) :
    CongMod N a b ↔ ∀ v, CongMod N (a v) (b v) := by
  constructor
  · rintro ⟨w, hw⟩ v
    exact ⟨w v, by rw [hw]; rfl⟩
  · intro h
    choose w hw using h
    exact ⟨w, funext fun v => by rw [hw v]; rfl⟩
end GlobalTheory.GSep.ExactSums
