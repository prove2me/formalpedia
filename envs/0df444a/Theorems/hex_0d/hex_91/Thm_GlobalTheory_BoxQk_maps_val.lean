-- Prove2me | Theorems.hex_0d.hex_91.Thm_GlobalTheory_BoxQk_maps_val
-- name    : GlobalTheory.BoxQk.maps_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:55:24.337288+00:00
-- url     : https://prove2.me/theorems/0d9163e0-1ee8-5bdf-ae42-5368bee71b8b
-- title:
--   Box Qk: maps val
-- statement:
--   The Box Qk construction uses the maps val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsBoxMaps.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsBoxMaps.lean#L115-L123

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxQk
open GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι}
  {J' : ((TF (R := R) F).left ⟶ D'.P.A.left) → D'.P.L.ι}
variable (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ hJ'

theorem GlobalTheory.BoxQk.maps_val {b' : TF (R := R) F ⟶ D'.P.A} {b : Fin j → (TF (R := R) F ⟶ D.P.A)} {χ : D'.X}
    (hψ : ∀ i a, DegPre.gtφ D' F b' χ a ≫ (pD.pw.pr i).left = 𝟙 _ ≫ DegPre.gtφ D F (b i) (pD.xe χ i) a)
    (t' : LB.Gen (LB.LinComb D'.P.L (DegPre.gtφ D' F b' χ) DegPre.gtε))
    (t : ∀ i, LB.Gen (LB.LinComb D.P.L (DegPre.gtφ D F (b i) (pD.xe χ i)) DegPre.gtε))
    (H : LB.Gen.Maps (LB.linCombIso pD.w _ DegPre.gtε) t'
        (GeneratorPullback.boxGen D.P.L (fun i => (pD.pw.pr i).left) _ DegPre.gtε (fun i =>
          GeneratorPullback.pullAlong D.P.L (pD.pw.pr i).left (𝟙 _) _ DegPre.gtε _ (hψ i) (t i)))) :
    omL pD y J J' (cP D' _ χ) b' * val t' (𝟙 _) y J' = ∏ i, val (t i) (𝟙 _) y J := by sorry
