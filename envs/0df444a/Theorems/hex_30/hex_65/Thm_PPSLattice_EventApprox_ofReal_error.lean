-- Prove2me | Theorems.hex_30.hex_65.Thm_PPSLattice_EventApprox_ofReal_error
-- name    : PPSLattice.EventApprox.ofReal_error
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:28:19.983347+00:00
-- url     : https://prove2.me/theorems/3065497e-940b-5ed7-9e20-f58c9a9a9bc3
-- title:
--   Real absolute event bounds imply additive event approximation
-- statement:
--   For two discrete probability laws, assume that every event has absolute real-valued probability difference at most a nonnegative real ε. The two laws then satisfy the additive event approximation predicate with the extended nonnegative real image of ε.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, §3 (statistical closeness and computational indistinguishability), §3.1 and Assumption 3.4, and §4.4 (hybrid arguments). These are general lemmas underlying the finite-coin implementation.

import Mathlib
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec

open PPSLattice
open scoped ENNReal BigOperators

theorem PPSLattice.EventApprox.ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by sorry
