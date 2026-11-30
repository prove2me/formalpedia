-- Prove2me | Theorems.hex_38.hex_60.Thm_GlobalTheory_Reg_CellChart_reframe_pt
-- name    : GlobalTheory.Reg.CellChart.reframe_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:26:58.487184+00:00
-- url     : https://prove2.me/theorems/38600291-9796-4296-acc7-e98340467418
-- title:
--   Cell Chart: reframe pt
-- statement:
--   The Cell Chart construction uses the reframe pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFlagCellChartOverFramedAffineOpen.lean#L255-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFlagCellChartOverFramedAffineOpen.lean#L255-L260

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (bc : FrBC Xo c) {A : Type} [CommRing A] [Algebra c.F A] {yA : FrPt Xo c A}
  (σ : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ))) {R : Type} [CommRing R] [Algebra c.F R]
  (q : MvPolynomial (FlagVar Dw) A ≃ₐ[c.F] R) {y₀ y : FrPt Xo c R}

theorem GlobalTheory.Reg.CellChart.reframe_pt (h₀ : FrMap (cst q) yA y₀) (hy : Reframe (cellM σ fun v => q (MvPolynomial.X v)) y₀ y)
    {S : Type} [CommRing S] [Algebra c.F S] {ψ : R →ₐ[c.F] S} {z₀ z : FrPt Xo c S}
    (hz₀ : FrMap (ψ.comp (cst q)) yA z₀) (hz : FrMap ψ y z) :
    Reframe (cellM σ fun v => ψ (q (MvPolynomial.X v))) z₀ z := by sorry
