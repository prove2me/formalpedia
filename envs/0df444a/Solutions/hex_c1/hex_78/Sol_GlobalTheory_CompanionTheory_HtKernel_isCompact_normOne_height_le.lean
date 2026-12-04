-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.isCompact_normOne_height_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:41:31.865136+00:00
-- url     : https://prove2.me/submissions/8877718c-e97d-46a8-965d-22e791978923

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_3d.hex_73.Thm_GlobalTheory_CompanionTheory_HtKernel_isCompact_height_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution (K : Type) [Field K] [NumberField K] (n : ℕ) (Y : ℝ) :
    IsCompact {g : G1 K n | AutomorphicForm.height (g : AdelicGLn.AdelicGL K n) ≤ Y} :=
  (isClosed_normOneGL (K := K) (n := n)).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_height_le K n Y)
end GlobalTheory.CompanionTheory.HtKernel
