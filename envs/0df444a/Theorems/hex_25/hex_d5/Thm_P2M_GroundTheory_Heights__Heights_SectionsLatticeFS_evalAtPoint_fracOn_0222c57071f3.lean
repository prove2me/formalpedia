-- Prove2me | Theorems.hex_25.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_evalAtPoint_fracOn_0222c57071f3
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_evalAtPoint_fracOn_0222c57071f3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:21.606065+00:00
-- url     : https://prove2.me/theorems/25d5d8da-40df-5997-8529-bfaec4903b53
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS eval At Point frac On 0222c57071f3: P2 M Ground Theory Heights  Heights Sections Lattice FS eval At Point frac On 0222c57071f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS eval At Point frac On 0222c57071f3 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS eval At Point frac On 0222c57071f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSCoord.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSCoord.lean#L51-L73

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_3a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_evalAtPoint_fracOn_0222c57071f3 {ρ : A →+* ℂ} (x : (self A N).complexPoints ρ) {j : Fin (N + 1)}
    (hp : (self A N).point x ∈ ProjSpace.stdOpen A N j) {n : ℕ} {P : MvPolynomial (Fin (N + 1)) A}
    (hP : P ∈ ProjSpace.grading A N n) :
    (self A N).evalAtPoint x (germR (X := (self A N).X) hp (fracOn hP j)) = evalAt ρ x.1.rep P / x.1.rep j ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«evalAtPoint_fracOn» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_evalAtPoint_fracOn_0222c57071f3
