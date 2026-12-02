-- Prove2me | Theorems.hex_44.hex_9d.Thm_FQFT_proper_time_truncation_eq
-- name    : FQFT.proper_time_truncation_eq
-- status  : Proved
-- author  : @LG
-- created : 2026-12-01T13:00:18.81637+00:00
-- url     : https://prove2.me/theorems/449dac3d-050f-580a-ad72-3867991e7966
-- title:
--   Finite proper-time identity for the regulated scalar kernel
-- statement:
--   For real $q>0$, $\Lambda>0$, and $T\ge1$, the finite proper-time integral is exactly
--
--   $$
--   \frac{1}{\Lambda^2}\int_1^T \exp\!\left(-\tau\frac{q}{\Lambda^2}\right)d\tau
--   =\frac{\exp(-q/\Lambda^2)-\exp(-Tq/\Lambda^2)}{q}.
--   $$
--
--   This is the finite-cutoff integral identity associated with the scalar kernel in Eq. (98).
-- source:
--   J. W. Moffat, “Beyond the Standard Model,” arXiv:hep-ph/9802228v3 (1998), §III, Eq. (98), p. 15: https://arxiv.org/abs/hep-ph/9802228v3

import Mathlib
import Definitions.hex_80.hex_e6.Def_FQFT_proper_time_kernel

import Mathlib
import Definitions.hex_80.hex_e6.Def_FQFT_proper_time_kernel

namespace FQFT

theorem proper_time_truncation_eq (q Λ T : ℝ) (hq : 0 < q) (hΛ : 0 < Λ) (hT : 1 ≤ T) :
    truncatedProperTimeKernel q Λ T =
      (Real.exp (-q / Λ ^ 2) - Real.exp (-T * (q / Λ ^ 2))) / q := by
  sorry

end FQFT
