-- Prove2me | solution 2 for GlobalTheory.OmegaFrobenius.unrealify_realify
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:08.220291+00:00
-- url     : https://prove2.me/submissions/3f169349-b84c-4bd4-834e-1ceb31580de4

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarUpqHasOmegaDensity
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmul
import Definitions.hex_ac.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaLebesgueMeasure
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_50.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousGrpHom
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityLieAlgebraOfOmegaDensity
import Theorems.hex_ec.hex_e9.Thm_GlobalTheory_ClosedMatGroup_unrealify_realify

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.OmegaFrobenius
open Formalism.BasicNotions (lieU UpqT entries IsOmegaLeb ballU OmegaDensity)
theorem solution {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : unrealify (realify n X) = X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
