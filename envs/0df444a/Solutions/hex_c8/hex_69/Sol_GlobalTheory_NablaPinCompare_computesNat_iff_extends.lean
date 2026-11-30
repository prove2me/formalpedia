-- Prove2me | solution 1 for GlobalTheory.NablaPinCompare.computesNat_iff_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:04.675227+00:00
-- url     : https://prove2.me/submissions/37fd4da5-e6b1-42e2-9847-59423efffb63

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
import Theorems.hex_c2.hex_e4.Thm_GlobalTheory_NablaPinCompare_existsUnique_germ
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_NablaPinCompare_isGaugedChart_iff_chartAt
import Theorems.hex_0a.hex_a9.Thm_GlobalTheory_NablaPinCompare_exists_sameData
import Theorems.hex_04.hex_48.Thm_GlobalTheory_NablaPinCompare_computesNat_iff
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
variable {S : Type} [CommRing S] [Algebra c.F S] {y : FrPt Xo c S}
variable {d : ℕ} {j : JetPts Xo.univ.t.G y.x d} {e : FrameFam Xo.univ.t.G y.x Xo.univ.t.PP.L j} {B : FBar H S d}
  {cf : Lt1 Dw → Fin d → S} {h : Germ.PS S 2 d} {eL : FrameL Xo.univ.t.G y.x Xo.univ.t.PP.L j}
namespace GlobalTheory.NablaPinCompare
theorem _root_.solution (v : ∀ k : ℤ, SecAt y k → (Lt1 Dw →₀ ℕ) → S) :
    (∃ C : BarChart y, Compat C ∧ ComputesNat C v) ↔
      ∃ v', IsNablaAt y v' ∧ ∀ (k : ℕ) F α, v k F α = v' k F α := by
  constructor
  · rintro ⟨C, ht, hv⟩
    obtain ⟨j, e, eL, hC⟩ := exists_sameData C
    have hg := isGaugedChart_iff_chartAt.2 ⟨C, hC, ht⟩
    choose f hf hu using existsUnique_germ hg
    refine ⟨fun k F α => IndefiniteRowSideFullHecke.HarmonicChartValues.chartVal c _ _ _ k (f k F) α,
      ⟨_, j, e, _, _, _, eL, hg, fun k F => ⟨f k F, hf k F, fun _ => rfl⟩⟩, fun k F α => ?_⟩
    obtain ⟨f', h1, h2⟩ := (computesNat_iff hC v).1 hv k F
    rw [h2 α, hu k F f' h1]
  · rintro ⟨v', ⟨d, j, e, B, cf, h, eL, hg, hv⟩, hvv⟩
    obtain ⟨C, hC, ht⟩ := isGaugedChart_iff_chartAt.1 hg
    exact ⟨C, ht, (computesNat_iff hC v).2 fun k F =>
      (hv k F).imp fun f hf => ⟨hf.1, fun α => (hvv k F α).trans (hf.2 α)⟩⟩
end GlobalTheory.NablaPinCompare
