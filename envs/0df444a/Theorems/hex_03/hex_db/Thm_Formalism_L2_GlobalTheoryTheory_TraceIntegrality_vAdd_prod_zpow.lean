-- Prove2me | Theorems.hex_03.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_prod_zpow
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.vAdd_prod_zpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:21.151486+00:00
-- url     : https://prove2.me/theorems/03db233f-5850-51e1-9fe0-608b23a3cf22
-- title:
--   Trace Integrality: v Add prod zpow
-- statement:
--   The Trace Integrality construction uses the v Add prod zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean#L102-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean#L102-L114

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_f8.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.vAdd_prod_zpow (w : HeightOneSpectrum (𝓞 K)) {S : Type} (T : Finset S) (x : S → K) (hx : ∀ s, x s ≠ 0) (a : S → ℤ) :
    vAdd w (∏ s ∈ T, x s ^ a s) = ∑ s ∈ T, a s * vAdd w (x s) := by sorry
