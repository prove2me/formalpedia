-- Prove2me | Theorems.hex_2b.hex_5e.Thm_GlobalTheory_PolDeg_TautBaseModel_not_forall_exists_data
-- name    : GlobalTheory.PolDeg.TautBaseModel.not_forall_exists_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:30.395171+00:00
-- url     : https://prove2.me/theorems/2b5eb7fd-8847-5032-a1b0-cdd2b6492144
-- title:
--   Taut Base Model: not forall exists data
-- statement:
--   The Taut Base Model construction uses the not forall exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L173-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L173-L185

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.TautBaseModel
variable {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W)

theorem GlobalTheory.PolDeg.TautBaseModel.not_forall_exists_data : ¬ ∀ {o W : Type} [CommRing o] [CommRing W] [IsDomain W] [IsLocalRing W] [IsNoetherianRing W]
    (T : TautBase o W) (N m n : ℕ) [IsDomain (MvPowerSeries (Fin N) W)]
    (ε : Fin N → LinearMap.BilinForm ℤ (Fin T.r → ℤ)),
    ∃ (Q : Data (MvPowerSeries (Fin N) W)) (e : Q.X ≃+ (Fin T.r → ℤ)) (β : Q.B.left ⟶ T.B.left),
      IsGrpPullback Q.B T.B (spMap MvPowerSeries.C) β ∧
      (∀ a, (Q.c a).left ≫ β = spMap MvPowerSeries.C ≫ (T.c₀ (e a)).left) ∧
      ∀ a b, ∃ k : (FractionRing (MvPowerSeries (Fin N) W))ˣ,
        (k : FractionRing (MvPowerSeries (Fin N) W)) = Taut.perFactor W m N n T.r ε (e a) (e b) ∧ Q.TauCoord a b k := by sorry
