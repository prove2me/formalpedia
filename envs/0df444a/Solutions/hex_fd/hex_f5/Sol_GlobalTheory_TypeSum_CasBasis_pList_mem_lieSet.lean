-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.pList_mem_lieSet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:39.24477+00:00
-- url     : https://prove2.me/submissions/6a73c82f-5b02-4335-92a7-3b57b7aa72b3

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
import Theorems.hex_e6.hex_18.Thm_GlobalTheory_TypeSum_CasBasis_smul_unitE_add_mem_opp
import Theorems.hex_64.hex_ce.Thm_GlobalTheory_TypeSum_CasBasis_smul_unitE_sub_mem_opp
import Theorems.hex_c7.hex_18.Thm_GlobalTheory_TypeSum_CasBasis_star_invSqrtTwo
import Theorems.hex_ac.hex_1f.Thm_GlobalTheory_TypeSum_CasBasis_star_invSqrtTwo_mul_I
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution {X : Mx n} (hX : X ∈ pList ε) : X ∈ lieSet ε := by
  simp only [pList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hX
  obtain ⟨p, hp, hX⟩ := hX
  have hs : ε p.1 ≠ ε p.2 := by
    simp [pairs] at hp
    exact hp.2.2
  rcases hX with rfl | rfl
  · exact smul_unitE_add_mem_opp hs star_invSqrtTwo
  · exact smul_unitE_sub_mem_opp hs star_invSqrtTwo_mul_I
