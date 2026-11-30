-- Prove2me | Theorems.hex_27.hex_28.Thm_ThreeSum_Auxiliary_moduli_product
-- name    : ThreeSum.Auxiliary.moduli_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:18:40.879888+00:00
-- url     : https://prove2.me/theorems/27281849-9366-4350-acf3-5f49901c7e38
-- title:
--   Auxiliary: moduli product
-- statement:
--   The Auxiliary construction uses the moduli product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/Auxiliary.lean#L35-L40
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/Auxiliary.lean#L35-L40

import Definitions.hex_b3.hex_4b.Def_Submission_ThreeSum_PrimeChain
import Definitions.hex_f2.hex_33.Def_Submission_ThreeSum_PrimeDensity
import Mathlib.RingTheory.Coprime.Lemmas
import Definitions.hex_3a.hex_3d.Def_Submission_ThreeSum_Auxiliary
set_option autoImplicit false
open ThreeSum ThreeSum.Auxiliary
open Finset
open scoped BigOperators

theorem ThreeSum.Auxiliary.moduli_product (C : Finset ℕ) :
    (∏ p ∈ moduli C, p) = (∏ p ∈ C, p : ℕ) := by sorry
