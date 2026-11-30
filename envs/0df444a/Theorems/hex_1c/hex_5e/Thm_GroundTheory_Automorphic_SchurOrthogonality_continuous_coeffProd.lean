-- Prove2me | Theorems.hex_1c.hex_5e.Thm_GroundTheory_Automorphic_SchurOrthogonality_continuous_coeffProd
-- name    : GroundTheory.Automorphic.SchurOrthogonality.continuous_coeffProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:24.294121+00:00
-- url     : https://prove2.me/theorems/1c5e3180-d8a8-4539-a5ea-7f427971f94e
-- title:
--   Schur Orthogonality: continuous coeff Prod
-- statement:
--   The Schur Orthogonality construction uses the continuous coeff Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L152-L155

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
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
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z ν}

theorem GroundTheory.Automorphic.SchurOrthogonality.continuous_coeffProd {π : Representation ℂ G V} {σ : Representation ℂ G W}
    (hπs : IsSmooth π) (hσs : IsSmooth σ) (v : V) (φ : Module.Dual ℂ V) (w : W)
    (ψ : Module.Dual ℂ W) : Continuous (coeffProd π σ v φ w ψ) := by sorry
