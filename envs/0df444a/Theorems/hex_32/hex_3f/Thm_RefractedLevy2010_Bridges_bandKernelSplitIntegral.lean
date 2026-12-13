-- Prove2me | Theorems.hex_32.hex_3f.Thm_RefractedLevy2010_Bridges_bandKernelSplitIntegral
-- name    : RefractedLevy2010.Bridges.bandKernelSplitIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:54.139613+00:00
-- url     : https://prove2.me/theorems/323f9be7-bee0-51ab-b789-7cd6e6f19a86
-- title:
--   Split the refracted kernel integral at the refraction threshold
-- statement:
--   Separate the two branches, disregard the singleton boundary, and reduce the entire kernel to the classical scale below the threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.bandKernelSplitIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q δ b a : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hba : b ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (B : Set ℝ) (hB : MeasurableSet B) :
    let D := B ∩ Icc 0 b
    let E := B ∩ Ioc b a
    let M := B ∩ Icc 0 a
    ∀ x ∈ Icc 0 a,
      IntegrableOn (kernel W V δ b x) M ∧
      IntegrableOn (fun y => w W V δ b x y) D ∧
      (∫ y in M,kernel W V δ b x y) =
        (∫ y in D,w W V δ b x y) + (∫ y in E,V (x-y)) ∧
      (x ≤ b → (∫ y in M,kernel W V δ b x y) = ∫ y in D,W (x-y))  := by sorry
