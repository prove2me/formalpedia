-- Prove2me | Theorems.hex_08.hex_e5.Thm_RefractedLevy2010_Bridges_positiveResidueRootFamily
-- name    : RefractedLevy2010.Bridges.positiveResidueRootFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:42:00.168012+00:00
-- url     : https://prove2.me/theorems/08e5532e-d035-50f6-863c-abcf0839db2d
-- title:
--   Complete injective root family for positive residues and nonpositive poles
-- statement:
--   Complete injective root family for positive residues and nonpositive poles.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Finset Filter
open scoped Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.positiveResidueRootFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (ha : Function.Injective a) (hb : ∀ i, 0 < b i)
    (i₀ : ι) (ha0 : a i₀ = 0) (hNeg : ∀ i ≠ i₀, a i < 0)
    (c p : ℝ) (hc : 0 < c) (hp : 0 < p)
    (hp0 : c-∑ i,b i/(p-a i)=0) :
    let F (t : ℝ) := c-∑ i,b i/(t-a i)
    ∃ T : ι → ℝ, Function.Injective T ∧ T i₀ = p ∧
      (∀ i ≠ i₀, T i < 0) ∧
      (∀ i j, T i ≠ a j) ∧
      (∀ i,F (T i)=0) ∧
      ∀ t, (∀ j,t ≠ a j) → (F t=0 ↔ ∃ i,t=T i)  := by sorry
