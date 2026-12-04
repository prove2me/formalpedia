-- Prove2me | Theorems.hex_0b.hex_30.Thm_GlobalTheory_UT_EndBaseChange_act_iff
-- name    : GlobalTheory.UT.EndBaseChange.act_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:03:08.570171+00:00
-- url     : https://prove2.me/theorems/0b30e7b2-b96f-557f-be3c-d8b6546af1c6
-- title:
--   End Base Change: act iff
-- statement:
--   The End Base Change construction uses the act iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationEndomorphismsToCompleteDvr.lean#L159-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationEndomorphismsToCompleteDvr.lean#L159-L212

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.EndBaseChange
open GlobalTheory.ArcPull GlobalTheory.PullLinear
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
variable {φ : R →+* R'} {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')

theorem GlobalTheory.UT.EndBaseChange.act_iff {a : D.P.A ⟶ D.P.A} {a' : D'.P.A ⟶ D'.P.A} (ha : a'.left ≫ proj hD = proj hD ≫ a.left)
    {h : D.X → D.X} {h' : D'.X → D'.X} (hx : ∀ χ, hD.xe (h' χ) = h (hD.xe χ))
    (u : ∀ χ, LB.Gen (LB.LinComb D.P.L (Sum.elim (D.Oφ (𝟙 _) (h χ)) (D.Oφ a χ)) (Sum.elim Oε Oinvε)))
    (u' : ∀ χ, LB.Gen (LB.LinComb D'.P.L (Sum.elim (D'.Oφ (𝟙 _) (h' χ)) (D'.Oφ a' χ)) (Sum.elim Oε Oinvε)))
    (vu : ∀ χ (T : Over (Spec (CommRingCat.of R'))) (p : T ⟶ D'.P.A) (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J',
        Good D.P.L z J → Good D'.P.L z J' → val (u (hD.xe χ)) ((r ≫ p.left) ≫ proj hD) z J =
          (∏ k, om hD.w z J J' (r ≫ D'.Oφ p (h' χ) k) ^ Oinvε k)⁻¹ *
            (∏ k, om hD.w z J J' (r ≫ D'.Oφ (p ≫ a') χ k) ^ Oinvε k) * val (u' χ) (r ≫ p.left) z J')
    {F : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F]
    {g₁ g₂ : GtPtF D F} {g₁' g₂' : GtPtF D' F} (h₁ : IsPullGtF φ hD F g₁ g₁') (h₂ : IsPullGtF φ hD F g₂ g₂') :
    (g₂.b = g₁.b ≫ a ∧ ∀ χ z J, Good D.P.L z J →
      val (g₂.s χ) (𝟙 _) z J = val (g₁.s (h χ)) (𝟙 _) z J * val (u χ) g₁.b.left z J) ↔
    (g₂'.b = g₁'.b ≫ a' ∧ ∀ χ z J, Good D'.P.L z J →
      val (g₂'.s χ) (𝟙 _) z J = val (g₁'.s (h' χ)) (𝟙 _) z J * val (u' χ) g₁'.b.left z J) := by sorry
