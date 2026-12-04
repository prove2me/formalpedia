-- Prove2me | Theorems.hex_0a.hex_b8.Thm_Formalism_L2_KerInert_PullbackComparison_lamC_sum_mul
-- name    : Formalism.L2.KerInert.PullbackComparison.lamC_sum_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:47:20.718203+00:00
-- url     : https://prove2.me/theorems/0ab8db3c-aef7-5d15-900e-a35bcf286eb9
-- title:
--   Pullback Comparison: lam C sum mul
-- statement:
--   The Pullback Comparison construction uses the lam C sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L457-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L457-L468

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

theorem Formalism.L2.KerInert.PullbackComparison.lamC_sum_mul {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {ι : Type*} (s : Finset ι) (x y : ι → ℂ)
    (hx : ∀ i, x i ∈ Qbar) (hy : ∀ i, y i ∈ Qbar) :
    lamC lam (∑ i ∈ s, x i * y i) = ∑ i ∈ s, lamC lam (x i) * lamC lam (y i) := by sorry
