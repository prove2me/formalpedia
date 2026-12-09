-- Prove2me | Theorems.hex_0f.hex_51.Thm_QuantumLTF_Membership_Supplement_estimate_vector_injective
-- name    : QuantumLTF.Membership.Supplement.estimate_vector_injective
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:27.438291+00:00
-- url     : https://prove2.me/theorems/0f514f1c-0058-528c-a82b-3da9686ede4a
-- title:
--   Estimate vector uniquely determines its fixed-point words
-- statement:
--   Estimate vector uniquely determines its fixed-point words.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Section5OrientationLayout

open Classical in
theorem QuantumLTF.Membership.Supplement.estimate_vector_injective (n a f : ℕ) :
    Function.Injective (estimateVector (n:=n) (a:=a) f) := by sorry
