-- Prove2me | Theorems.hex_2d.hex_66.Thm_TrulySubquadratic3SUM_threeSum_bound
-- name    : TrulySubquadratic3SUM.threeSum_bound
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-15T00:03:31.108741+00:00
-- url     : https://prove2.me/theorems/2d667393-a394-5cfe-b00b-ccd40695089b
-- title:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time
-- statement:
--   Deterministic integer 3SUM in $O(n^{1.9202794081847461})$ word-RAM time: one program decides 3SUM on every instance, and for every $\kappa$ its running time is $O(n^r)$ with $r=19202794081847461/10^{16}$ on inputs of polynomial magnitude, for all sufficiently large word sizes. Internal threshold $1920279408184742288378697551909589122/10^{36}$ is strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0).

import Definitions.hex_d9.hex_90.Def_WSubmission
set_option autoImplicit false

theorem TrulySubquadratic3SUM.threeSum_bound :
    EndStatement.ThreeSum.SolvedInTime (19202794081847461 / 10000000000000000 : ℚ) := by sorry
