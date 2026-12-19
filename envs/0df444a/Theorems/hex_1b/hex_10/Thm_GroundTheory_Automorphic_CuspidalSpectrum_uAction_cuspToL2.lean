-- Prove2me | Theorems.hex_1b.hex_10.Thm_GroundTheory_Automorphic_CuspidalSpectrum_uAction_cuspToL2
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.uAction_cuspToL2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:43.333397+00:00
-- url     : https://prove2.me/theorems/1b1013f4-1b46-5d1c-976a-428182bdd36e
-- title:
--   Cuspidal Spectrum: u Action cusp To L2
-- statement:
--   The Cuspidal Spectrum construction uses the u Action cusp To L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CuspSmooth.lean#L100-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CuspSmooth.lean#L100-L147

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction RightCosetSpace UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
set_option maxHeartbeats 1000000

theorem GroundTheory.Automorphic.CuspidalSpectrum.uAction_cuspToL2 {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n) (u : UEnv K n) :
    ((isExpLieAlgebra K n).uAction (archRepT μ) u
        ⟨cuspVecL μ φ, isSmoothVector_cuspToL2 μ hφ⟩ : CuspL2 μ) =
      cuspVecL μ (uActionCusp K n u φ) := by sorry
