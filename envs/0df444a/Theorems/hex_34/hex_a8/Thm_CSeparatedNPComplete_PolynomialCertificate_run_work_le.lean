-- Prove2me | Theorems.hex_34.hex_a8.Thm_CSeparatedNPComplete_PolynomialCertificate_run_work_le
-- name    : CSeparatedNPComplete.PolynomialCertificate.run_work_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T06:50:48.973928+00:00
-- url     : https://prove2.me/theorems/34a803da-616c-48ed-af10-5696ac2c09b7
-- title:
--   Polynomial Certificate: run work le
-- statement:
--   The Polynomial Certificate construction uses the run work le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/tomo61098/c-separated-np-complete-lean/blob/d70de3f969dd580506e0835f7d7773890b0a6eaa/CSeparatedNPComplete/PolynomialCertificate.lean#L77-L86
-- source:
--   https://github.com/tomo61098/c-separated-np-complete-lean/blob/d70de3f969dd580506e0835f7d7773890b0a6eaa/CSeparatedNPComplete/PolynomialCertificate.lean#L77-L86

module
public import Definitions.hex_47.hex_13.Def_CSeparatedNPComplete_PartitionEquivalence
public import Mathlib.Data.Nat.Size
public import Definitions.hex_10.hex_d0.Def_CSeparatedNPComplete_PolynomialCertificate
set_option autoImplicit true
@[expose] public section
public section
open CSeparatedNPComplete CSeparatedNPComplete.PolynomialCertificate

theorem CSeparatedNPComplete.PolynomialCertificate.run_work_le (xs : List (ℕ × Bool)) :
    (run xs).work ≤ 16 * xs.length * (budget xs + 1) := by sorry
