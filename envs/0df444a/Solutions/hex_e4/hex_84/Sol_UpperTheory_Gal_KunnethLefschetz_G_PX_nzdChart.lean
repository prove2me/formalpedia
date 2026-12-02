-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.PX.nzdChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:07:54.676886+00:00
-- url     : https://prove2.me/submissions/0998cf53-5e8c-4fff-9164-cbfea4f059b8

import Mathlib
import Definitions.hex_dc.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_ChartRange
import Definitions.hex_41.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_ChartNzdAlg
import Definitions.hex_ba.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_EtaleSplit
import Definitions.hex_03.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_NzdChart
import Theorems.hex_12.hex_0e.Thm_UpperTheory_Gal_KunnethLefschetz_G_PX_chartNzdAlg
import Theorems.hex_40.hex_52.Thm_UpperTheory_Gal_KunnethLefschetz_G_PX_etaleSplit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz.G.PX
namespace UpperTheory.Gal.KunnethLefschetz.G.PX
theorem _root_.solution :
    ∀ {K : Type} [CommRing K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {D : E.LineData Y} {d : ℕ} (B : Blow q i π D d) (α : B.ι) (k : Fin d), (π.appLE (B.V α) ((B.c α).C k) ((B.c α).C_le k)).hom ((B.c α).t k) ∈ nonZeroDivisors Γ(Y, (B.c α).C k) := by
  intro K _ W Z Y q i π D d B α k
  exact UpperTheory.Gal.KunnethLefschetz.G.PX.chartNzdAlg
    (MvPolynomial.eval₂Hom (Pb.strV q (B.V α)) (B.c α).x)
    (π.appLE (B.V α) ((B.c α).C k) ((B.c α).C_le k)).hom
    (B.c α).t ((B.c α).u k) k
    (UpperTheory.Gal.KunnethLefschetz.G.PX.etaleSplit B α) ((B.c α).surj k) ((B.c α).rel k)
end UpperTheory.Gal.KunnethLefschetz.G.PX
