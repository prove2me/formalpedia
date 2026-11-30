-- Prove2me | solution 1 for GlobalTheory.NablaPinCompare.frameEquiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:06:01.356299+00:00
-- url     : https://prove2.me/submissions/87ab2ea0-c7d3-46a4-b8d2-4f8139fcccdd

import Mathlib
import Definitions.hex_da.hex_d2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HarmonicChartValues
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Definitions.hex_7b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NilpotentSubOrigin
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsNabNotIsNablaPin
import Theorems.hex_d4.hex_44.Thm_GlobalTheory_FrameCompare_frEquiv_apply
import Theorems.hex_68.hex_8d.Thm_GlobalTheory_GermSectionCompare_frameEquiv_apply
import Theorems.hex_dd.hex_a8.Thm_GlobalTheory_GermSectionCompare_genCast_rfl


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
open GlobalTheory GlobalTheory.NablaPinCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames GlobalTheory.IndefiniteRowSideFullHecke.HarmonicChartValues GlobalTheory.GermSectionCompare
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {d : ℕ} {j : JetPts t.G x0 d}
namespace GlobalTheory.NablaPinCompare
theorem _root_.solution (e : FrameFam t.G x0 t.PP.L j) : frameEquiv t x0 j e = FrameCompare.frEquiv t x0 j e := by
  have key : ∀ {T : Over X0} {p q : Fin 2 → (T ⟶ t.G)} (h : p = q) (h' : lamφ t.G p = lamφ t.G q)
      (g : LB.Gen (cubeLB t.G p t.PP.L)), genCast (L := t.PP.L) lamε h' g = FrameCompare.castGen t h g := by
    intro T p q h h' g
    subst h
    unfold FrameCompare.castGen
    exact genCast_rfl (L := t.PP.L) lamε g
  funext m
  rw [frameEquiv_apply, FrameCompare.frEquiv_apply]
  exact key (FrameCompare.pair_eq t x0 j m) _ (e m)
end GlobalTheory.NablaPinCompare
