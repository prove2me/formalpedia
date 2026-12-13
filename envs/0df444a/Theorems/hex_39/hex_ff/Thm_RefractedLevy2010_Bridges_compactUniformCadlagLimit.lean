-- Prove2me | Theorems.hex_39.hex_ff.Thm_RefractedLevy2010_Bridges_compactUniformCadlagLimit
-- name    : RefractedLevy2010.Bridges.compactUniformCadlagLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:41:58.122268+00:00
-- url     : https://prove2.me/theorems/39ff2b35-be35-583a-94e4-145edac6930c
-- title:
--   A compact-uniform limit of cadlag paths is cadlag
-- statement:
--   A compact-uniform limit of cadlag paths is cadlag.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Filter Set
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.compactUniformCadlagLimit (F : ℕ → ℝ≥0 → ℝ) (G : ℝ≥0 → ℝ)
    (hR : ∀ n t,ContinuousWithinAt (F n) (Ici t) t)
    (hL : ∀ n t,0<t → ∃ l,Tendsto (F n) (𝓝[<] t) (𝓝 l))
    (hU : ∀ T,TendstoUniformlyOn F G atTop (Iic T)) :
    (∀ t,ContinuousWithinAt G (Ici t) t) ∧
    ∀ t,0<t → ∃ l,Tendsto G (𝓝[<] t) (𝓝 l)  := by sorry
