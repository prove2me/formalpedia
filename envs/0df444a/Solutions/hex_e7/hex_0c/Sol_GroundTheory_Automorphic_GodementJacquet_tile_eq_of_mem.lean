-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.tile_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:04.71395+00:00
-- url     : https://prove2.me/submissions/36fbc3e2-ccca-4165-9729-2d7a0d14fc42

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero m] {j j' : ℤ} {g : GL (Fin m) F} (h : g ∈ tile F m j)
    (h' : g ∈ tile F m j') : j = j' := by
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have a : (j - j') * m < m := by linarith
  have b : (j' - j) * m < m := by linarith
  have a' : j - j' < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have b' : j' - j < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  omega
end GroundTheory.Automorphic.GodementJacquet
