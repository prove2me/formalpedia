-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_2_reverse
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T21:15:54.128095+00:00
-- url     : https://prove2.me/submissions/9b270325-6dc6-46a4-ac65-fc557180f0f3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_5c.hex_23.Thm_Kyprianou_Ch10_Lamperti_reverse_cadlag_modification
import Theorems.hex_7d.hex_be.Thm_Kyprianou_Ch10_Lamperti_reverse_coupled_construction

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- Reverse Lamperti (Theorem 10.2, coupled-extension form) is reduced to
two children. R1 (`reverse_cadlag_modification`) repairs obstruction O1:
the a.s.-cadlag CSBP Y has a modification Y' with the same laws whose
paths are right-continuous at every time for every ω, keeping the
branching / path-Markov / identified-mechanism packages and agreeing with
Y's lampertiReverse values a.s. R2 (`reverse_coupled_construction`) is the
Lamperti inverse construction on that modification: it builds the coupled
extension Ω' carrying the spectrally positive Lévy process X with
independent killing of killed Laplace exponent T, exponential killing at
rate T.killing, pushforward laws equal to Y's, and the a.s. killed-path
identity with lampertiReverse Y along the lift. The assembly is the
anonymous constructor after unfolding `theorem10_2_reverse_extended`;
no glue is needed because R2's conclusion is stated for the original Y. -/
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDPathwise.theorem10_2_reverse_extended T := by
  intro T Ω m Y hB hM hCad hId
  obtain ⟨Y', hLaw, hRc, hB', hM', hId', hAgree⟩ :=
    Kyprianou.Ch10.Lamperti.reverse_cadlag_modification Ω m Y T hB hM hCad hId
  exact Kyprianou.Ch10.Lamperti.reverse_coupled_construction Ω m Y Y' T
    hB' hM' hId' hRc hLaw hAgree
