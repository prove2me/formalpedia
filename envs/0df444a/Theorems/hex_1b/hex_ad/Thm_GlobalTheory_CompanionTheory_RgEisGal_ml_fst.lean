-- Prove2me | Theorems.hex_1b.hex_ad.Thm_GlobalTheory_CompanionTheory_RgEisGal_ml_fst
-- name    : GlobalTheory.CompanionTheory.RgEisGal.ml_fst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T11:58:51.40655+00:00
-- url     : https://prove2.me/theorems/1bada4da-43b8-4a3f-bca6-cfc0a190b8bc
-- title:
--   Rg Eis Gal: ml fst
-- statement:
--   The Rg Eis Gal construction uses the ml fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GalleryOfTubesAndCrossing.lean#L92-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GalleryOfTubesAndCrossing.lean#L92-L92

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_6b.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAffLine
import Definitions.hex_eb.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChamberPairThreeFour
import Definitions.hex_fe.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripEntireOfFac
import Definitions.hex_6a.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GalleryOfTubesAndCrossing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisGal
variable (N : ℝ) (l : ℂ × ℂ)

theorem GlobalTheory.CompanionTheory.RgEisGal.ml_fst : (ml N l).1 = nz N l := by sorry
