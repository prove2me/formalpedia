-- Prove2me | Theorems.hex_36.hex_aa.Thm_actuarial_d_second_assurance_partition
-- name    : actuarial_d_second_assurance_partition
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-13T07:03:02.648215+00:00
-- url     : https://prove2.me/theorems/36aae19d-2f77-4c5a-8a48-e361d7bf216c
-- title:
--   Second-death assurance partition
-- statement:
--   Second-death assurance partition. Strict later-death claims and tied deaths exhaust observed second-death claims. The settlement date, survivor entitlement, financial discount and relevant joint-law assumptions are those declared in the formal model.
--
--   Mathematical relation:
--
--   $$
--   A^{(2)}=A_{x\succ y}^{(2)}+A_{y\succ x}^{(2)}+A_{\text{tie}}
--   $$
-- source:
--   Originally derived two-life finite-grid definition or theorem, motivated by S. David Promislow (2015), Fundamentals of Actuarial Mathematics, third edition, Chapter 10, Section 10.8.2, p. 154. The published reference supplies actuarial context, while the formal statement and joint-law conventions are new. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_6e.hex_cb.Def_actuarial_d_assureFirst
import Definitions.hex_ec.hex_05.Def_actuarial_d_assureSecond
import Definitions.hex_1a.hex_43.Def_actuarial_d_assureXFirst
import Definitions.hex_86.hex_2b.Def_actuarial_d_assureYFirst
import Definitions.hex_03.hex_e7.Def_actuarial_d_assureTie
import Definitions.hex_ee.hex_32.Def_actuarial_d_assureXSecond
import Definitions.hex_29.hex_5f.Def_actuarial_d_assureYSecond

open ActuarialJointD

theorem actuarial_d_second_assurance_partition (h : ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ → ℝ) : assureSecond h p d = assureXSecond h p d + assureYSecond h p d + assureTie h p d := by sorry
