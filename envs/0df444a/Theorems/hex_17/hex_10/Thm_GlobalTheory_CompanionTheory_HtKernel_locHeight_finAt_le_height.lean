-- Prove2me | Theorems.hex_17.hex_10.Thm_GlobalTheory_CompanionTheory_HtKernel_locHeight_finAt_le_height
-- name    : GlobalTheory.CompanionTheory.HtKernel.locHeight_finAt_le_height
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:56:54.506173+00:00
-- url     : https://prove2.me/theorems/17106222-a5ed-5bcd-98d9-150031373626
-- title:
--   Ht Kernel: loc Height fin At le height
-- statement:
--   The Ht Kernel construction uses the loc Height fin At le height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L254-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIntegralGLOfLocHeightLt.lean#L254-L268

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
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
open AutomorphicForm
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
attribute [local instance] properSpace_adic

theorem GlobalTheory.CompanionTheory.HtKernel.locHeight_finAt_le_height (g : AdelicGLn.AdelicGL K n) (v : HeightOneSpectrum (𝓞 K)) :
    locHeight (finAt v g) ≤ AutomorphicForm.height g := by sorry
