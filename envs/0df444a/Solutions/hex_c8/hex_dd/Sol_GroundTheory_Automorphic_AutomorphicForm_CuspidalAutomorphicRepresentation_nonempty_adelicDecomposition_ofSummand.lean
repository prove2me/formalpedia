-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.nonempty_adelicDecomposition_ofSummand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:45:34.144849+00:00
-- url     : https://prove2.me/submissions/a3a777f5-bc63-4cf5-b5f1-4c0d08e88453

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Theorems.hex_f4.hex_0a.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRep_nonempty_adelicDecomposition
import Theorems.hex_98.hex_81.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_nonempty_adelicDecomposition
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Automorphic_AutomorphicForm_nonempty_adelicDecomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open CuspidalSpectrum Parabolic
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable (π : CuspidalAutomorphicRepresentation K n)
variable {μ : Measure (Reduction.normOneGL K n)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
theorem _root_.solution (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible)
    (hne : summandCuspForms V ≠ ⊥) :
    Nonempty (AdelicDecomposition (ofSummand V hV hirr hne).toModule) :=
  (ofSummand V hV hirr hne).nonempty_adelicDecomposition
end GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
