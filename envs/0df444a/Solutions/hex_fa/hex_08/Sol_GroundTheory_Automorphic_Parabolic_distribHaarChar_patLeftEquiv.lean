-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.distribHaarChar_patLeftEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:34:10.821133+00:00
-- url     : https://prove2.me/submissions/c571b1c9-cf23-47e7-ba5b-f502146c113a

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_13.hex_99.Thm_GroundTheory_Automorphic_Measures_distribHaarChar_eq_one_of_mapsTo_box
import Theorems.hex_54.hex_e2.Thm_GroundTheory_Automorphic_Measures_mem_box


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
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]
variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT
variable {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hU
variable (hTt : ∀ i j k, T i j → T j k → T i k)
include hTt
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {k : GL (Fin n) F} (hk : k ∈ U ⊓ integralGL F n) :
    distribHaarChar (PatIdx T → F) (patLeftEquiv T hT hU hTt hk.1) = 1 := by
  have hbox : ∀ {k' : GL (Fin n) F}, k' ∈ integralGL F n → ∀ X ∈ Measures.box F (PatIdx T),
      patLeft T k' X ∈ Measures.box F (PatIdx T) := by
    intro k' hk' X hX
    rw [Measures.mem_box] at hX ⊢
    intro p
    show ((k' : Matrix (Fin n) (Fin n) F) * patMat F T X) p.1.1 p.1.2 ∈ 𝒪[F]
    rw [mul_apply]
    refine sum_mem fun l _ => mul_mem (((mem_integralGL_iff F n).1 hk').1 _ _) ?_
    by_cases hl : T l p.1.2
    · rw [patMat_apply_of_mem T hl]
      exact hX _
    · rw [patMat_apply_of_not T hl]
      exact zero_mem _
  exact Measures.distribHaarChar_eq_one_of_mapsTo_box (fun X hX => hbox hk.2 X hX)
    (fun X hX => hbox ((integralGL F n).inv_mem hk.2) X hX)
end GroundTheory.Automorphic.Parabolic
