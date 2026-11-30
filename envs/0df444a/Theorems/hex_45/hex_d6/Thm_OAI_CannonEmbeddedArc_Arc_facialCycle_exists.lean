-- Prove2me | Theorems.hex_45.hex_d6.Thm_OAI_CannonEmbeddedArc_Arc_facialCycle_exists
-- name    : OAI.CannonEmbeddedArc.Arc.facialCycle_exists
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-27T12:48:30.781136+00:00
-- url     : https://prove2.me/theorems/45d6fcdd-68ca-4262-9ae1-13b8689030f0
-- title:
--   OAI.CannonEmbeddedArc.Arc.facialCycle_exists: intermediate lemma from OpenAI, A Modulus Proof of Cannon's Conjecture (result family 246)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CannonRelease.cannon`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A Modulus Proof of Cannon's Conjecture (result family 246)*, OpenAI Math Release, September 23, 2026, result family 246, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.CannonEmbeddedArc.Arc.facialCycle_exists` of [lean/OAI/Geometry/Cannon/Cannon/PlaneTopology/Crossing.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Cannon/Cannon/PlaneTopology/Crossing.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.CannonEmbeddedArc.Arc`, with `open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry`):
--
--   ```lean
--   lemma facialCycle_exists (F : ι → Arc ℂ)
--       (hF : Pairwise fun i j=>Compatible (F i) (F j))
--       (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
--       (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
--       (d : Faces F) (hthree : (faceVertices F d).card=3) : Nonempty (FacialCycle F d)
--   ```
--
--   **Definitions.** The statement is written with `OAI.CannonEmbeddedArc.Arc`, `OAI.CannonEmbeddedArc.Arc.Compatible`, `OAI.CannonEmbeddedArc.Arc.Faces`, `OAI.CannonEmbeddedArc.Arc.FacialCycle` and `OAI.CannonEmbeddedArc.Arc.faceVertices` (definitions bundle `OAIQ046C000` of this split).
--
--   **Used by.** The proofs of `OAI.CannonEmbeddedArc.Arc.DevelopedFaces.univalent_triangles` and `OAI.CannonRelease.boundary_packing_relative_tests` of this split import it.
-- source:
--   OpenAI, A Modulus Proof of Cannon's Conjecture (result family 246), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 246; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Modulus-Proof-of-Cannons-Conjecture-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Cannon/Cannon/PlaneTopology/Crossing.lean (declaration OAI.CannonEmbeddedArc.Arc.facialCycle_exists)

import Mathlib
import Definitions.hex_36.hex_60.Def_OAIQ046C000

section

attribute [-instance] _root_.Convexity.StdSimplex.instInhabited _root_.Convexity.StdSimplex.instNonempty _root_.Convexity.StdSimplex.instSubsingleton _root_.Convexity.StdSimplex.instUnique _root_.Convexity.StdSimplex.topologicalSpace _root_.OAI.CannonPlanar.instLocallyPathConnectedSpaceElemRealUnitInterval_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
lemma facialCycle_exists (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (d : Faces F) (hthree : (faceVertices F d).card=3) : Nonempty (FacialCycle F d) := by
  sorry

end CannonEmbeddedArc.Arc

end
end
end
end

end OAI
end
