-- Prove2me | Theorems.hex_12.hex_b3.Thm_Noncomputability_Advances_Strong_HasExponent_power
-- name    : Noncomputability.Advances.Strong.HasExponent.power
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:21:05.630743+00:00
-- url     : https://prove2.me/theorems/12b3d243-19ed-5814-a157-1744ced35b54
-- title:
--   The operational decoding exponent scales exactly under grouping
-- statement:
--   For a memoryless channel $N$ and a real rate $r$, let $s_n(N,r)$ be the optimal average success probability for $\lceil2^{nr}\rceil$ equiprobable messages and arbitrary joint block codes. Suppose $E(N,r)$ exists as the limit of $-n^{-1}\log_2 s_n(N,r)$. For every integer $m\ge1$ the corresponding grouped limit exists and
--
--   $$
--   E(N^{\otimes m},mr)=mE(N,r).
--   $$
--
--   This allows a fixed additive accuracy for the grouped exponent to give finer accuracy for the original exponent.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, proof of Corollary 8, lines 2343–2351.

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel
import Definitions.hex_28.hex_57.Def_NCChannels
open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong

theorem Noncomputability.Advances.Strong.HasExponent.power {T : Channel} {r e : ℝ} (h : HasExponent T r e) (m : ℕ) :
    HasExponent (T.power m) (↑(m+1:ℕ)*r) (↑(m+1:ℕ)*e) := by sorry
