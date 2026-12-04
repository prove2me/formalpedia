-- Prove2me | Theorems.hex_0c.hex_d7.Thm_Formalism_L2_KerInert_PullbackComparison_mem_smulLat
-- name    : Formalism.L2.KerInert.PullbackComparison.mem_smulLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:51:24.841971+00:00
-- url     : https://prove2.me/theorems/0cd7b6e6-a13f-5199-859c-126a29f600cb
-- title:
--   Pullback Comparison: mem smul Lat
-- statement:
--   The Pullback Comparison construction uses the mem smul Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L522-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L522-L525

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.KerInert.PullbackComparison.mem_smulLat {N : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (x : Fin N → D.host.E) : x ∈ SDLat.smulLat γ M ↔ ∃ y ∈ M, γ.mulVec y = x := by sorry
