-- Prove2me | Theorems.hex_1e.hex_7b.Thm_RefractedLevy2010_Bridges_uniformLimitNoPositiveJumps
-- name    : RefractedLevy2010.Bridges.uniformLimitNoPositiveJumps
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:59:32.775917+00:00
-- url     : https://prove2.me/theorems/1e7bb5d6-9233-523d-86c9-580652e842ed
-- title:
--   Compact-uniform path limits retain the absence of positive jumps
-- statement:
--   Compact-uniform path limits retain the absence of positive jumps.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.uniformLimitNoPositiveJumps (F : ℕ → ℝ≥0 → ℝ) (G : ℝ≥0 → ℝ)
    (hF : ∀ n t l,0<t → Tendsto (F n) (𝓝[<] t) (𝓝 l) → F n t ≤ l)
    (hLeft : ∀ n t,0<t → ∃ l,Tendsto (F n) (𝓝[<] t) (𝓝 l))
    (hU : ∀ T : ℝ≥0,TendstoUniformlyOn F G atTop (Iic T)) :
    ∀ t l,0<t → Tendsto G (𝓝[<] t) (𝓝 l) → G t ≤ l  := by sorry
