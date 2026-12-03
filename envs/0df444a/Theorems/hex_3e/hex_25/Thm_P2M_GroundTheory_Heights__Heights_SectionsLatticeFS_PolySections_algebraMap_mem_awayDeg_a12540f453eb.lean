-- Prove2me | Theorems.hex_3e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_algebraMap_mem_awayDeg_a12540f453eb
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_algebraMap_mem_awayDeg_a12540f453eb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:22.028664+00:00
-- url     : https://prove2.me/theorems/3e25e382-e119-5ca3-a6de-3d0b5e41d75f
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections algebra Map mem away Deg a12540f453eb: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections algebra Map mem away
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections algebra Map mem away Deg a12540f453eb construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections algebra Map mem away Deg a12540f453eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L107-L114

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
import Theorems.hex_bc.hex_80.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_xprod_mem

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
  GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra algebraOfOver
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
variable {A : Type u} [CommRing A] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_algebraMap_mem_awayDeg_a12540f453eb {n : ℕ} {P : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ grading A N n)
    (i : Fin 1 → Fin (N + 1)) :
    algebraMap (MvPolynomial (Fin (N + 1)) A) (Localization.Away (xprod (A := A) i)) P ∈
      ProjTwist.awayDeg (grading A N) (xprod_mem i) (Nat.succ_pos 0) (n : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«algebraMap_mem_awayDeg» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_algebraMap_mem_awayDeg_a12540f453eb
