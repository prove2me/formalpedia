-- Prove2me | solution 1 for FD1D.bellman_root_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:14.367506+00:00
-- url     : https://prove2.me/submissions/bd171f5a-1871-41d8-a19c-f76b0e424532

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Theorems.hex_95.hex_1e.Thm_FD1D_root_bellman_identity

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {h y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -(h ^ 2) / 3 ≤ B h 0 y := by
  have hpoly :
      0 ≤ 5 + (1 - y) * (3 + 7 * y + 14 * y ^ 2 + 21 * y ^ 3) := by
    positivity
  have hrhs :
      0 ≤ h ^ 2 * (1 - y) *
        (5 + (1 - y) * (3 + 7 * y + 14 * y ^ 2 + 21 * y ^ 3)) / 24 := by
    positivity
  nlinarith [root_bellman_identity h y]
end FD1D
