-- Prove2me | Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
-- name    : RefractedLevy2010.Bridges.translateTailLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:30:08.152842+00:00
-- url     : https://prove2.me/theorems/339ba2f0-3d8b-5778-bcf2-55de55915e3e
-- title:
--   Shift the lower integration boundary in a scale-function Laplace tail
-- statement:
--   Use translation invariance of Lebesgue measure and separate the deterministic exponential factor.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.translateTailLaplace (W : ℝ → ℝ) (r a b : ℝ)
    (hI : IntegrableOn (fun s => Real.exp (-r*s)*W s) (Ioi (a+b))) :
    IntegrableOn (fun s => Real.exp (-r*s)*W (a+s)) (Ioi b) ∧
      tailLaplace (fun s => W (a+s)) r b =
        Real.exp (r*a)*tailLaplace W r (a+b)  := by sorry
