-- Prove2me | solution 1 for GlobalTheory.BoxTauLin.boxTauBal_of_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:31:48.564813+00:00
-- url     : https://prove2.me/submissions/906c06bf-3323-4592-9095-ea0f43e53f2d

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_b2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TauBalPow
import Definitions.hex_b5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxTauBalOfLinear
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_BoxTauLin_isMonHom_of_coord
import Theorems.hex_05.hex_04.Thm_GlobalTheory_TauBalBox_tauBal_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxTauLin
namespace GlobalTheory.BoxTauLin
theorem _root_.solution : GlobalFnsSt →
    ∀ (R : Type) [CommRing R] [IsDomain R] (D' D : DegPre R) (n : ℕ) (pD : IsPowDeg D' D n)
    (f g : D.P.A ⟶ D.P.A) (f' g' : D'.P.A ⟶ D'.P.A) (a a' : D.X → D.X), IsMonHom f → IsMonHom g →
    (∀ i, f' ≫ pD.pw.pr i = pD.pw.pr i ≫ f) → (∀ i, g' ≫ pD.pw.pr i = pD.pw.pr i ≫ g) →
    RosatiAdj D.P.A D.P.L f g → (∀ y, D.c (a y) = D.c y ≫ f) → (∀ y, D.c (a' y) = D.c y ≫ g) →
    D.TauBal f g a a' →
    D'.TauBal f' g' (fun y => pD.xe.symm fun i => a (pD.xe y i))
      (fun y => pD.xe.symm fun i => a' (pD.xe y i)) := by
  intro hG R _ _ D' D n pD f g f' g' a a' hf hg ef eg hr ca ca' hT
  exact GlobalTheory.TauBalBox.tauBal_pow hG R n D D' pD f g f' g' hf hg (isMonHom_of_coord pD.pw f f' ef)
    (isMonHom_of_coord pD.pw g g' eg) ef eg hr a a' _ _
    (fun x i => by rw [AddEquiv.apply_symm_apply]) (fun x i => by rw [AddEquiv.apply_symm_apply]) ca ca' hT
end GlobalTheory.BoxTauLin
