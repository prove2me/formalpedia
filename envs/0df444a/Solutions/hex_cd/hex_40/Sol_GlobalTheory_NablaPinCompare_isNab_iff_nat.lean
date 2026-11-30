-- Prove2me | solution 1 for GlobalTheory.NablaPinCompare.isNab_iff_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:14:52.729038+00:00
-- url     : https://prove2.me/submissions/765d61c0-80db-44e3-a767-734a66deb03f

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
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_NablaPinCompare_isGaugedChart_iff_chartAt
import Theorems.hex_04.hex_48.Thm_GlobalTheory_NablaPinCompare_computesNat_iff
import Theorems.hex_c8.hex_69.Thm_GlobalTheory_NablaPinCompare_computesNat_iff_extends
import Theorems.hex_1e.hex_02.Thm_GlobalTheory_NablaPinCompare_isNab_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}
namespace GlobalTheory.NablaPinCompare
theorem _root_.solution [StarRing (𝓞 E)] (nab : NabV Xo c) :
    IsNab Xo c nab ↔ (∀ a : 𝓞 E, star a = H.bar a) ∧
      ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S),
        ∃ (d : ℕ) (j : JetPts Xo.univ.t.G y.x d) (e : FrameFam Xo.univ.t.G y.x Xo.univ.t.PP.L j) (B : FBar H S d)
          (cf : Lt1 Dw → Fin d → S) (h : Germ.PS S 2 d) (eL : FrameL Xo.univ.t.G y.x Xo.univ.t.PP.L j),
          IsGaugedChart y j e B cf h eL ∧ ∀ (k : ℕ) (F : SecAt y k), ∃ f : Germ.PS S 1 d, IsGermIn eL k F f ∧
            ∀ α : Lt1 Dw →₀ ℕ, nab y k F α = IndefiniteRowSideFullHecke.HarmonicChartValues.chartVal c B cf h k f α := by
  refine (isNab_iff nab).trans (and_congr_right fun _ => ⟨?_, fun h => ?_⟩)
  · rintro ⟨nab', h, ha⟩ S _ _ y
    obtain ⟨d, j, e, B, cf, g, eL, hg, hv⟩ := h S y
    exact ⟨d, j, e, B, cf, g, eL, hg, fun k F =>
      (hv k F).imp fun f hf => ⟨hf.1, fun α => (ha S y k F α).trans (hf.2 α)⟩⟩
  · have h' : ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S),
        ∃ v', IsNablaAt y v' ∧ ∀ (k : ℕ) F α, nab y k F α = v' k F α := fun S _ _ y => by
      obtain ⟨d, j, e, B, cf, g, eL, hg, hv⟩ := h S y
      obtain ⟨C, hC, ht⟩ := isGaugedChart_iff_chartAt.1 hg
      exact (computesNat_iff_extends fun k F α => nab y k F α).1 ⟨C, ht, (computesNat_iff hC _).2 hv⟩
    choose v hv using h'
    exact ⟨fun y => v _ y, fun S _ _ y => (hv S y).1, fun S _ _ y => (hv S y).2⟩
end GlobalTheory.NablaPinCompare
