-- Prove2me | Theorems.hex_37.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ringHom_block_ext
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.ringHom_block_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:00.336028+00:00
-- url     : https://prove2.me/theorems/3776e93c-f7bd-52ff-a3da-9585d334ea57
-- title:
--   Giv: ring Hom block ext
-- statement:
--   The Giv construction uses the ring Hom block ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean#L31-L39

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
variable {T : Type} [Fintype T]

theorem GlobalTheory.CompanionTheory.Ar.Giv.ringHom_block_ext {R : Type} [CommRing R] {f g : MRing (stackedBlocks T) →+* R}
    (h1 : ∀ t, f (graphFirst t) = g (graphFirst t)) (h2 : ∀ t, f (graphSecond t) = g (graphSecond t)) :
    f = g := by sorry
