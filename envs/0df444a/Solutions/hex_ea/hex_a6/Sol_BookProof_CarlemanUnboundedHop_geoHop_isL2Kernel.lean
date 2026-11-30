-- Prove2me | solution 1 for BookProof.CarlemanUnboundedHop.geoHop_isL2Kernel
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-08T23:02:53.396127+00:00
-- url     : https://prove2.me/submissions/8fca0708-d70b-467a-abf6-4e9a7fa5d72a

-- Generated from ChapterCarlemanUnboundedHop.lean — solution of BookProof.CarlemanUnboundedHop.geoHop_isL2Kernel
import Mathlib
import Definitions.hex_be.hex_cb.Def_ChapterCarlemanUnboundedHop
import Theorems.hex_dc.hex_2a.Thm_BookProof_CarlemanUnboundedHop_geoHop_herm
import Theorems.hex_a7.hex_c1.Thm_BookProof_CarlemanUnboundedHop_geoHop_col
open BookProof.CarlemanUnboundedHop




open Finset

noncomputable section

variable {a : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {A θ Θ : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (b : ℕ → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) (hrho1 : rho < 1) :
    IsL2Kernel (geoHop b rho) := ⟨geoHop_herm b rho, fun k => geoHop_col hrho hrho1 k⟩
