-- Prove2me | solution 1 for GlobalTheory.NablaPinCompare.existsUnique_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:30:59.066128+00:00
-- url     : https://prove2.me/submissions/0908bb73-213d-403d-a501-5df2a9a9b961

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
import Theorems.hex_4c.hex_a0.Thm_GlobalTheory_NablaPinCompare_isGermIn_unique
import Theorems.hex_63.hex_d1.Thm_GlobalTheory_NablaPinCompare_exists_isGermIn
import Theorems.hex_2a.hex_3b.Thm_GlobalTheory_NablaPinCompare_isGaugedChart_iff
import Theorems.hex_f3.hex_89.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_val_eL_trunc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
variable {S : Type} [CommRing S] [Algebra c.F S] {y : FrPt Xo c S}
variable {d : ℕ} {j : JetPts Xo.univ.t.G y.x d} {e : FrameFam Xo.univ.t.G y.x Xo.univ.t.PP.L j} {B : FBar H S d}
  {cf : Lt1 Dw → Fin d → S} {h : Germ.PS S 2 d} {eL : FrameL Xo.univ.t.G y.x Xo.univ.t.PP.L j}
namespace GlobalTheory.NablaPinCompare
theorem _root_.solution (hg : IsGaugedChart y j e B cf h eL) (k : ℤ) (F : SecAt y k) :
    ∃! f, IsGermIn eL k F f := by
  obtain ⟨wP, ⟨hc, -⟩, ht, hL⟩ := isGaugedChart_iff.1 hg
  obtain ⟨f, hf⟩ := exists_isGermIn eL (fun m => (hL m).1) hc.trunc (fun m z J hJ =>
    (val_corr hJ (hL (m + 1)).2 _).trans ((val_eL_trunc hc _ wP ht m z J hJ).trans (val_corr hJ (hL m).2 _).symm)) k F
  exact ⟨f, hf, fun f' hf' => isGermIn_unique eL k F f' f hf' hf⟩
end GlobalTheory.NablaPinCompare
