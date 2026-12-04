-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhDec.DegreeP.dz_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:08:56.205612+00:00
-- url     : https://prove2.me/submissions/c895644f-ee03-4bf5-8426-0968c3f2a0db

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhDec GlobalTheory.CompanionTheory.RgExhDec.DegreeP
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.RgExhDec.DegreeP
theorem _root_.solution {a b : Fin 3} (h : a ≤ b) : dz a ≤ dz b := by
  revert a b; decide
end GlobalTheory.CompanionTheory.RgExhDec.DegreeP
