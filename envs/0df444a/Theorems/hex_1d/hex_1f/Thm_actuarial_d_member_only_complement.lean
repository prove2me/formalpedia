-- Prove2me | Theorems.hex_1d.hex_1f.Thm_actuarial_d_member_only_complement
-- name    : actuarial_d_member_only_complement
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-13T06:55:16.249979+00:00
-- url     : https://prove2.me/theorems/1d1f0e0d-6014-41f7-9fcc-2b2d2af0b976
-- title:
--   Member-only state difference
-- statement:
--   Member-only state difference. Member-only occupation excludes both-alive states. The settlement date, survivor entitlement, financial discount and relevant joint-law assumptions are those declared in the formal model.
--
--   Mathematical relation:
--
--   $$
--   I_{\text{x only}}=I_x-I_{\text{both}}
--   $$
-- source:
--   Originally derived two-life finite-grid definition or theorem, motivated by S. David Promislow (2015), Fundamentals of Actuarial Mathematics, third edition, Chapter 10, Section 10.2, p. 144. The published reference supplies actuarial context, while the formal statement and joint-law conventions are new. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_3e.hex_32.Def_actuarial_d_dead
import Definitions.hex_5b.hex_cd.Def_actuarial_d_both
import Definitions.hex_03.hex_8b.Def_actuarial_d_onlyX
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_1f.hex_f5.Def_actuarial_d_neither
import Definitions.hex_ad.hex_02.Def_actuarial_d_last

open ActuarialJointD

theorem actuarial_d_member_only_complement (i j t : ℕ) : onlyX i j t = alive i t - both i j t := by sorry
