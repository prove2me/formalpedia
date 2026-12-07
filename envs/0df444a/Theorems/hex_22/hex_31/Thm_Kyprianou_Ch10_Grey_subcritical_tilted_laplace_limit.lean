-- Prove2me | Theorems.hex_22.hex_31.Thm_Kyprianou_Ch10_Grey_subcritical_tilted_laplace_limit
-- name    : Kyprianou.Ch10.Grey.subcritical_tilted_laplace_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T16:12:13.37417+00:00
-- url     : https://prove2.me/theorems/223167a0-33c9-5864-8d54-1dc777230425
-- title:
--   The subcritical tilted Laplace limit has its exact extended reciprocal-gap formula
-- statement:
--   Take the increasing cutoff integral to its extended limit and multiply by the origin slope factor, including the divergent case.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.subcritical_tilted_laplace_limit (ψ : ℝ → ℝ) (ρ q x : ℝ) (hρ : 0 < ρ) (hq : 0 < q)
    (hψ : Continuous ψ) (hLow : ∀ s : ℝ, 0 < s → ρ*s ≤ ψ s)
    (v : Time → ℝ) (hv : ∀ t : Time, 0 < v t) (hV : ∀ t, v t ≤ q)
    (hMono : Antitone v) (hLim : Tendsto v atTop (nhds 0))
    (hSlope : Tendsto (fun t => ψ (v t) / v t) atTop (nhds ρ))
    (hGap : ∀ t : Time, Real.exp (ρ*(t : ℝ))*v t =
      q * Real.exp (-ρ * ∫ s in v t..q, (1/(ρ*s)-1/ψ s))) :
    Tendsto (fun t : Time => ENNReal.ofReal (Real.exp (-x*v t+ρ*(t : ℝ)) * ψ (v t)/ψ q))
      atTop
      (nhds (ENNReal.ofReal (ρ*q/ψ q) *
        expNegMass 1 (ENNReal.ofReal ρ *
          ∫⁻ s in Ioc (0 : ℝ) q, ENNReal.ofReal (1/(ρ*s)-1/ψ s) ∂volume))) := by sorry
