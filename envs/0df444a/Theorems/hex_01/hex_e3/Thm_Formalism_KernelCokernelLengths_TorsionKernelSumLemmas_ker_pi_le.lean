-- Prove2me | Theorems.hex_01.hex_e3.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_ker_pi_le
-- name    : Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.ker_pi_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:32:43.591031+00:00
-- url     : https://prove2.me/theorems/01e326e0-7667-4b81-acdb-c6b5cef4138d
-- title:
--   Torsion Kernel Sum Lemmas: ker pi le
-- statement:
--   The Torsion Kernel Sum Lemmas construction uses the ker pi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean#L175-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean#L175-L194

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.ker_pi_le {ι : Type} [Fintype ι] {R : Type} [CommRing R] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    Module.length R (LinearMap.ker (LinearMap.pi fun i => (f i).comp (LinearMap.proj (R := R)
      (φ := M) i))) ≤ ∑ i, Module.length R (LinearMap.ker (f i)) := by sorry
