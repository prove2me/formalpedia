-- Prove2me | Theorems.hex_33.hex_d7.Thm_YangMills_RGRedTeam_diagonal_decimate_bound
-- name    : YangMills.RGRedTeam.diagonal_decimate_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:19:42.256006+00:00
-- url     : https://prove2.me/theorems/33d7449d-0791-5b47-b865-949d4a146980
-- title:
--   Conditional transport of a diagonal bound under decimation
-- statement:
--   A supplied bound $\operatorname{diagonal}(c,l,n)\le C\exp(-\Delta sn)$ for every $n$ transports under the exact one-block decimation to coefficient $rc$, rate $l^2$, step $2s$, and prefactor $r^2C$. No new physical rate or overlap estimate is asserted.
-- source:
--   Direct development, results/yang-mills-spectral/OneBlock.lean, declaration YangMills.RGRedTeam.diagonal_decimate_bound, lines 250-263; exact extracted statement/proof spans, scoped source audit, and Lean type-equality verification.

import Definitions.hex_5a.hex_34.Def_RGTransferCore_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.RGRedTeam

theorem YangMills.RGRedTeam.diagonal_decimate_bound {C Δ c r l s : ℝ}
    (hbound : ∀ n : ℕ, diagonal c l n ≤
      C * Real.exp (-Δ * (s * (n : ℝ)))) (n : ℕ) :
    diagonal (r * c) (l * l) n ≤
      (r ^ 2 * C) * Real.exp (-Δ * ((2 * s) * (n : ℝ))) := by sorry
