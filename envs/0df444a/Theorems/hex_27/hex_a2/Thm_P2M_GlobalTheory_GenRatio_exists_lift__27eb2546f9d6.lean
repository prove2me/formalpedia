-- Prove2me | Theorems.hex_27.hex_a2.Thm_P2M_GlobalTheory_GenRatio_exists_lift__27eb2546f9d6
-- name    : P2M_GlobalTheory_GenRatio_exists_lift__27eb2546f9d6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:35:57.122712+00:00
-- url     : https://prove2.me/theorems/27a2569c-fa81-5958-af3b-536367667d83
-- title:
--   P2 M Global Theory Gen Ratio exists lift  27eb2546f9d6: P2 M Global Theory Gen Ratio exists lift  27eb2546f9d6
-- statement:
--   The P2 M Global Theory Gen Ratio exists lift  27eb2546f9d6 construction uses the P2 M Global Theory Gen Ratio exists lift  27eb2546f9d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumThetaGeneratorChartRatio.lean#L108-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumThetaGeneratorChartRatio.lean#L108-L118

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
variable {Y V s₀ w₀ w₁}

theorem P2M_GlobalTheory_GenRatio_exists_lift__27eb2546f9d6 {T : Type} [CommRing T] (z : Sp T ⟶ Xo.XF c) {x : Sp T ⟶ Xo.X} (hx : z ≫ pullback.fst _ _ = x)
    {Z : Scheme.{0}} (g : Z ⟶ Gx x) : ∃ f : Z ⟶ Y.oF.t.G.left,
      f ≫ Y.m0.toSABMap.φ = g ≫ (snd (Over.mk x) Xo.univ.t.G).left ∧
      f ≫ Y.oF.t.G.hom = g ≫ (fst (Over.mk x) Xo.univ.t.G).left ≫ z := by sorry

alias «GlobalTheory».«GenRatio».«exists_lift'» := P2M_GlobalTheory_GenRatio_exists_lift__27eb2546f9d6
