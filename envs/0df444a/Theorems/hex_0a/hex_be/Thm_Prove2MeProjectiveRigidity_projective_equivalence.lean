-- Prove2me | Theorems.hex_0a.hex_be.Thm_Prove2MeProjectiveRigidity_projective_equivalence
-- name    : Prove2MeProjectiveRigidity.projective_equivalence
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:51:31.341778+00:00
-- url     : https://prove2.me/theorems/0abee198-22be-5254-beb9-19f3f28bf779
-- title:
--   Projectivity from equality of all finite order-type laws
-- statement:
--   Let two Borel probability measures on the plane give zero mass to every affine line and have identical law of the labeled triple-orientation array for every iid sample size. If the first support has Hausdorff dimension greater than one, there is an invertible real projectivity defined off a null line whose pushforward of the first measure equals the second. [Original source](https://arxiv.org/html/1811.02236v1#Thmtheorem5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/de-verclos-projective-rigidity/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/de-verclos-projective-rigidity/AUDIT.md)
-- source:
--   Goaoc, Hubard, de Joannis de Verclos, Sereni and Volec, Limits of Order Types, Conjecture 5; de Joannis de Verclos thesis, Conjecture 1.38, https://arxiv.org/html/1811.02236v1#Thmtheorem5

import Definitions.hex_c4.hex_3b.Def_Prove2MeProjectiveRigidity

open Prove2MeProjectiveRigidity

open scoped BigOperators

theorem Prove2MeProjectiveRigidity.projective_equivalence (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν)
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n)
    (hdim : 1 < dimH (support μ)) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
      μ {p | (A.mulVec (liftPoint p)) 2 = 0} = 0 ∧
      MeasureTheory.Measure.map (project A) μ = ν := by sorry
