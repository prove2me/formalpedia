-- Prove2me | Theorems.hex_22.hex_95.Thm_Lyu2026GHZDepth_lemma1_cut
-- name    : Lyu2026GHZDepth.lemma1_cut
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:59.967774+00:00
-- url     : https://prove2.me/theorems/229544b8-995c-52f0-b02a-516fc8a4814f
-- title:
--   Lemma 1 for cuts: psi(z_A) psi(zbar_A) = psi(0^N) psi(1^N)
-- statement:
--   If psi is a product over pi and A is a union of blocks of pi, then psi(z_A) psi(zbar_A) = psi(0^N) psi(1^N).
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Lemma 1

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem lemma1_cut {N : ℕ} {π : QPartition N} {ψ : Vec N} (hψ : IsProductOver π ψ)
    {A : Finset (Fin N)} (hA : CutIn π A) :
    ψ (cutStr A) * ψ (flipStr (cutStr A)) = ψ (zeroStr N) * ψ (oneStr N) := by
  sorry

end Lyu2026GHZDepth
