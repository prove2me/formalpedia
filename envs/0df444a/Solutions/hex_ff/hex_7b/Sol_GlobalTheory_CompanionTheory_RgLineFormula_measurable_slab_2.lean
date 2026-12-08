-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgLineFormula.measurable_slab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:26.974722+00:00
-- url     : https://prove2.me/submissions/1dd2d03a-0565-425f-8956-ffb2a7155463

import Mathlib
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_9e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InitialStatement
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_08.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgLineFormula
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.FlagMeas Formalism.MainNotions.S
theorem solution : Measurable slab := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold slab; first | fun_prop | continuity | measurability | simp_all | aesop)
