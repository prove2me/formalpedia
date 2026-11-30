-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.sqrtModularLeviPar_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:34:23.937697+00:00
-- url     : https://prove2.me/submissions/bd49c809-ec4f-41b7-ad6b-facf9649b618

import Mathlib
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
import Theorems.hex_cc.hex_d7.Thm_GroundTheory_Automorphic_Parabolic_sqrtModular_leviIncl_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa MeasureTheory Measure Topology Set ValuativeRel Measures GLnLocal
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : Refines β γ) (q : leviPar F n β γ)
    (hq : (q : GL (Fin n) F) ∈ unipotentRadical F n γ) : sqrtModularLeviPar F n β γ q = 1 := by
  have h1 : sqrtModular F n γ ⟨q, q.2.2⟩ = 1 := sqrtModular_of_mem _ hq
  have h2 : sqrtModular F n β (leviIncl ⟨q, q.2.1⟩) = 1 := sqrtModular_leviIncl_of_mem _ hq
  have h3 := sqrtModular_refine h q
  rw [h1] at h3
  have h2' : sqrtModular F n β ⟨q, levi_le_blockUpper q.2.1⟩ = 1 := h2
  rw [h2', one_mul] at h3
  exact h3.symm
end GroundTheory.Automorphic.Parabolic
