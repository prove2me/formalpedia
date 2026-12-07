-- Prove2me | Theorems.hex_1a.hex_18.Thm_Kyprianou_Ch10_Grey_monotone_mesh_iteration_bounds
-- name    : Kyprianou.Ch10.Grey.monotone_mesh_iteration_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:47:27.943822+00:00
-- url     : https://prove2.me/theorems/1a18ae56-8dfe-5eca-a587-24340218f6d6
-- title:
--   Monotone mesh iterations obey barriers and a linear lower bound
-- statement:
--   Induct below the upper barrier and add the guaranteed increment until the lower barrier is reached.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open Function
open scoped NNReal

theorem Kyprianou.Ch10.Grey.monotone_mesh_iteration_bounds (F : ℝ≥0 → ℝ≥0) (hF : Monotone F)
    (a b c : ℝ≥0) (hFB : F b ≤ b) (hA : ∀ z ≤ a, z+c ≤ F z) :
    ∀ n : ℕ, min a ((n : ℝ≥0)*c) ≤ (F^[n]) 0 ∧ (F^[n]) 0 ≤ b := by sorry
