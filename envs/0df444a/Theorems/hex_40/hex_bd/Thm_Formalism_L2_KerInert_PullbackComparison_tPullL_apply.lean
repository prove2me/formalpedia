-- Prove2me | Theorems.hex_40.hex_bd.Thm_Formalism_L2_KerInert_PullbackComparison_tPullL_apply
-- name    : Formalism.L2.KerInert.PullbackComparison.tPullL_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:51:43.61681+00:00
-- url     : https://prove2.me/theorems/40bdd8e1-abba-5d4a-8648-366992632678
-- title:
--   Pullback Comparison: t Pull L apply
-- statement:
--   The Pullback Comparison construction uses the t Pull L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L390-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L390-L392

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem Formalism.L2.KerInert.PullbackComparison.tPullL_apply (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (γ' : Matrix (Fin N') (Fin N') D.host.E) (z : VC D N N') :
    tPullL cc δ γ γ' z = tPull D (tor0 D cc δ) γ γ' z := by sorry
