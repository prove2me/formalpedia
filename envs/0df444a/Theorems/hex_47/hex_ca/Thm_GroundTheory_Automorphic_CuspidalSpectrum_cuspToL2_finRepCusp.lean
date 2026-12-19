-- Prove2me | Theorems.hex_47.hex_ca.Thm_GroundTheory_Automorphic_CuspidalSpectrum_cuspToL2_finRepCusp
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.cuspToL2_finRepCusp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:50.777117+00:00
-- url     : https://prove2.me/theorems/47caf84d-94cc-5f32-8b99-6de0f43d0c85
-- title:
--   Cuspidal Spectrum: cusp To L2 fin Rep Cusp
-- statement:
--   The Cuspidal Spectrum construction uses the cusp To L2 fin Rep Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CuspSmooth.lean#L169-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CuspSmooth.lean#L169-L179

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth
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
set_option maxHeartbeats 2000000

theorem GroundTheory.Automorphic.CuspidalSpectrum.cuspToL2_finRepCusp (h : AdelicGLn.FiniteAdelicGL K n) {φ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) :
    cuspVecL μ (finRepCusp K n h φ) =
      cuspRepT μ (retractOne (finEmb K n h)) (cuspVecL μ φ) := by sorry
