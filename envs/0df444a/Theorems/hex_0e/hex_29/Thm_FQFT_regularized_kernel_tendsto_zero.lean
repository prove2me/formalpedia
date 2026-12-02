-- Prove2me | Theorems.hex_0e.hex_29.Thm_FQFT_regularized_kernel_tendsto_zero
-- name    : FQFT.regularized_kernel_tendsto_zero
-- status  : Proved
-- author  : @LG
-- created : 2026-12-01T13:06:46.561751+00:00
-- url     : https://prove2.me/theorems/0e2954c2-7d67-5bc5-beab-16283c8b5042
-- title:
--   Ultraviolet decay of the regularized scalar kernel
-- statement:
--   For every fixed real scale $\Lambda>0$, the real-valued function $q\mapsto\exp(-q/\Lambda^2)/q$, defined on all real inputs using Lean's total division convention, tends to zero as $q$ tends to positive infinity. This is the high-$q$ decay of the scalar kernel, not a statement about convergence of general loop integrals.
-- source:
--   A direct consequence of Moffat (1998), §III, Eq. (98), https://arxiv.org/abs/hep-ph/9802228v3; the formal statement isolates the scalar kernel and does not assert convergence of loop integrals.

import Mathlib
import Definitions.hex_80.hex_e6.Def_FQFT_proper_time_kernel

import Mathlib
import Definitions.hex_80.hex_e6.Def_FQFT_proper_time_kernel

namespace FQFT

theorem regularized_kernel_tendsto_zero (Λ : ℝ) (hΛ : 0 < Λ) :
    Filter.Tendsto (fun q : ℝ => regularizedKernel q Λ) Filter.atTop (nhds 0) := by
  sorry

end FQFT
