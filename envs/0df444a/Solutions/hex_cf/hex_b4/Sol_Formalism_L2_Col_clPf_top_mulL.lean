-- Prove2me | solution 1 for Formalism.L2.Col.clPf_top_mulL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:57.233488+00:00
-- url     : https://prove2.me/submissions/83594561-f6b4-40c2-bf2c-1b96901a14c1

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {N A : ℕ} (hAN : A ≤ N) {G X : ℕ → ℕ → k} (hX : clPfPat k₀ rS r t N A X) {p p' : ℕ} (hp' : p' < A) :
    clPfMul N G X p p' = clPfMul A G X p p' := by
  unfold clPfPat at hX
  unfold clPfMul
  symm
  apply Finset.sum_subset
  · intro u hu
    rw [Finset.mem_range] at hu ⊢
    omega
  · intro u hu hnot
    rw [Finset.mem_range] at hu hnot
    by_contra h0
    have h0' : G p u * X u p' ≠ 0 := h0
    have h1 := (hX.2 u p' hu hp' (by omega) (right_ne_zero_of_mul h0')).1
    omega
end Formalism.L2.Col
