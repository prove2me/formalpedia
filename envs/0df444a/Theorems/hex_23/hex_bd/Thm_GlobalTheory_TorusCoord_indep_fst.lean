-- Prove2me | Theorems.hex_23.hex_bd.Thm_GlobalTheory_TorusCoord_indep_fst
-- name    : GlobalTheory.TorusCoord.indep_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:08:48.858798+00:00
-- url     : https://prove2.me/theorems/23bdfffe-ad5d-5a8a-b9ee-854068e60a8a
-- title:
--   Torus Coord: indep fst
-- statement:
--   The Torus Coord construction uses the indep fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsRatioPoints.lean#L21-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsRatioPoints.lean#L21-L63

import Mathlib
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusCoord

theorem GlobalTheory.TorusCoord.indep_fst {S : Scheme.{0}} {H B T : Over S} (q : H ⟶ B) [Flat q.left] [Surjective q.left]
    [QuasiCompact q.left] (hB : Function.Surjective (snd B T).left.appTop.hom)
    (ρ : Γ((H ⊗ T).left, ⊤))
    (hinv : ∀ (Z : Over S) (a a' : Z ⟶ H) (b : Z ⟶ T), a ≫ q = a' ≫ q →
      (lift a b).left.appTop.hom ρ = (lift a' b).left.appTop.hom ρ)
    {Z : Over S} (a a' : Z ⟶ H) (b : Z ⟶ T) :
    (lift a b).left.appTop.hom ρ = (lift a' b).left.appTop.hom ρ := by sorry
