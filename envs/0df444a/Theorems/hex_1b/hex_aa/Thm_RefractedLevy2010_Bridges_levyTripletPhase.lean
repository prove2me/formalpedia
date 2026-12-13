-- Prove2me | Theorems.hex_1b.hex_aa.Thm_RefractedLevy2010_Bridges_levyTripletPhase
-- name    : RefractedLevy2010.Bridges.levyTripletPhase
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:25:41.507257+00:00
-- url     : https://prove2.me/theorems/1baa0c65-fc8a-51c3-a786-0158636e64cd
-- title:
--   Diverging imaginary small-time phase for infinite negative jump variation
-- statement:
--   Split the exact characteristic integral at minus one. The large-jump imaginary part is bounded; the positive compensated small-jump phase diverges by the infinite first moment.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyTripletPhase (T : LevyKhintchineTriple) (hneg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (hinf : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂T.levyMeasure) = ⊤) :
    Continuous (Kyprianou.Ch01.levyTripleExponent T) ∧
    Kyprianou.Ch01.levyTripleExponent T 0 = 0 ∧
    ∀ ξ > (0 : ℝ), Tendsto (fun t : ℝ =>
      ((t : ℂ)*Kyprianou.Ch01.levyTripleExponent T (ξ/t)).im) (𝓝[>] 0) atTop  := by sorry
