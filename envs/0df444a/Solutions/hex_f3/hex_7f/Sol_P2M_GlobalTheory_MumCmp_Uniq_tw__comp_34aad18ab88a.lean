-- Prove2me | solution 1 for P2M_GlobalTheory_MumCmp_Uniq_tw__comp_34aad18ab88a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:04:21.612751+00:00
-- url     : https://prove2.me/submissions/9283463f-9ca6-4e0c-a05c-e394f115107b

import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_fa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegOfSameTorusTwist
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumCmp GlobalTheory.MumCmp.Uniq
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.MumCmp.Uniq
theorem _root_.solution (D₀ D₂ D : DegPre R) (Φ : D₂.P.A ⟶ D₀.P.A) (β : D₀.P.A ⟶ D.P.A) (b : 𝟙_ (Over (Sp R)) ⟶ D.P.A)
    (i : Fin 3) : twφ D₂ D (Φ ≫ β) b i = Φ.left ≫ twφ D₀ D β b i := by
  have hu : Φ ≫ toUnit D₀.P.A = toUnit D₂.P.A := toUnit_unique _ _
  fin_cases i
  · show (padd D.P.A (Φ ≫ β) (toUnit D₂.P.A ≫ b)).left = (Φ ≫ padd D.P.A β (toUnit D₀.P.A ≫ b)).left
    rw [padd, padd, ← Category.assoc Φ, comp_lift, ← Category.assoc Φ, hu]
  · show (toUnit D₂.P.A ≫ b).left = (Φ ≫ toUnit D₀.P.A ≫ b).left
    rw [← hu, Category.assoc]
  · show (toUnit D₂.P.A ≫ η[D.P.A]).left = (Φ ≫ toUnit D₀.P.A ≫ η[D.P.A]).left
    rw [← hu, Category.assoc]
end GlobalTheory.MumCmp.Uniq
