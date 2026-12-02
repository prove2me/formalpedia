-- Prove2me | Theorems.hex_11.hex_35.Thm_ErdosStraus242_family_mod11564_layer27
-- name    : ErdosStraus242.family_mod11564_layer27
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-01T18:56:51.091617+00:00
-- url     : https://prove2.me/theorems/11352327-563b-5051-9c90-3c6acd3fa8d4
-- title:
--   Distinct Erdős–Straus denominators for n ≡ −27 (mod 11564)
-- statement:
--   Every natural number n congruent to 11537 modulo 11564 admits a decomposition of 4/n into three distinct positive unit fractions. This auxiliary family applies in particular to the hard_core_840 prime residue classes when the same congruence holds.
-- source:
--   Desenvolvimento RH, Ricardo Marangoni Brandão Bueno, Codex and Fable; ES-PHIP-080/081, layer 27, certificate for 196561. Auxiliary to ErdosStraus242.hard_core_840 (f7e287e3-3713-433d-9c0a-049b8fefb2fb). No priority claim.

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242

theorem ErdosStraus242.family_mod11564_layer27 (n : ℕ) (h : n % 11564 = 11537) :
    ErdosStraus242.IsErdosStraus n := by sorry
