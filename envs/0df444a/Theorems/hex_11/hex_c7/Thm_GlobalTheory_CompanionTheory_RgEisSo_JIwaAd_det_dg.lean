-- Prove2me | Theorems.hex_11.hex_c7.Thm_GlobalTheory_CompanionTheory_RgEisSo_JIwaAd_det_dg
-- name    : GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.det_dg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:05:25.067308+00:00
-- url     : https://prove2.me/theorems/11c734e5-03c4-5bc4-8abb-d6dae921c8eb
-- title:
--   JIwa Ad: det dg
-- statement:
--   The JIwa Ad construction uses the det dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean#L20-L26

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_5f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapMemKGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo GlobalTheory.CompanionTheory.RgEisSo.JIwaAd
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.det_dg {i : ι} (hi : ∀ y, y = i) (x : Rˣ) : Matrix.GeneralLinearGroup.det (dg ι x) = x := by sorry
