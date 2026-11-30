-- Prove2me | Theorems.hex_22.hex_bb.Thm_GlobalTheory_CompanionTheory_IwahoriCount_finite_cosets
-- name    : GlobalTheory.CompanionTheory.IwahoriCount.finite_cosets
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:32:16.340284+00:00
-- url     : https://prove2.me/theorems/22bbf38d-def5-538c-a46f-4798b92ca1b4
-- title:
--   Iwahori Count: finite cosets
-- statement:
--   The Iwahori Count construction uses the finite cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetCountTail.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetCountTail.lean#L16-L20

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_9d.hex_dd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideExtra
import Definitions.hex_88.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCountTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.IwahoriTraceProof
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwahoriCount
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.CompanionTheory.IwahoriCount.finite_cosets {I : Subgroup G} (ho : IsOpen (I : Set G)) {D : Set G} (hD : IsCompact D) :
    {q : G ⧸ I | q.out ∈ D}.Finite := by sorry
