-- Prove2me | Theorems.hex_3c.hex_f8.Thm_Formalism_L2_KerInert_PullbackComparison_RP_eq
-- name    : Formalism.L2.KerInert.PullbackComparison.RP_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:42:25.999785+00:00
-- url     : https://prove2.me/theorems/3cf8512e-0e56-5fd2-ab91-bb2240ffcc41
-- title:
--   Pullback Comparison: RP eq
-- statement:
--   The Pullback Comparison construction uses the RP eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L137-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L137-L148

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.RP_eq (G : VC D N N' → ℂ) (hG : AnalyticOnNhd ℂ G Set.univ) (n : ℕ) :
    RP D G n = ∑ β ∈ Finset.finsuppAntidiag Finset.univ n, monomial β ((n.factorial : ℂ) * taylor D G β) := by sorry
