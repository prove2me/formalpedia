-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.kList_mem_lieSet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:27:48.463739+00:00
-- url     : https://prove2.me/submissions/225bf855-855a-48a1-b3e4-6e683d900c3c

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
import Theorems.hex_c8.hex_7e.Thm_GlobalTheory_TypeSum_CasBasis_smul_unitE_add_mem_same
import Theorems.hex_a6.hex_2f.Thm_GlobalTheory_TypeSum_CasBasis_smul_unitE_diag_mem
import Theorems.hex_86.hex_65.Thm_GlobalTheory_TypeSum_CasBasis_smul_unitE_sub_mem_same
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
theorem solution {X : Mx n} (hX : X ∈ kList ε) : X ∈ lieSet ε := by
  simp only [kList, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hX
  rcases hX with ⟨a, -, rfl⟩ | ⟨p, hp, hX⟩
  · exact smul_unitE_diag_mem a (by simp [Complex.star_def])
  · have hs : ε p.1 = ε p.2 := by
      simp [pairs] at hp
      exact hp.2.2
    rcases hX with rfl | rfl
    · exact smul_unitE_sub_mem_same hs star_invSqrtTwo
    · exact smul_unitE_add_mem_same hs star_invSqrtTwo_mul_I
