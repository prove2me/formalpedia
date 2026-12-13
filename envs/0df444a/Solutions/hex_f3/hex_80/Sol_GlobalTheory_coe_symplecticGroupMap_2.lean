-- Prove2me | solution 2 for GlobalTheory.coe_symplecticGroupMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:33.816799+00:00
-- url     : https://prove2.me/submissions/902571a7-6f8a-49f5-a837-c023a5323b6d

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module Function
open private exists_symmetric_X_invertible_add_mul_of_ker_inter_eq_bot from
  Mathlib.LinearAlgebra.SymplecticGroup
open GlobalTheory
variable {S R : Type*} [CommRing S] [CommRing R] {f : S →+* R}
  {l : Type*} [Fintype l] [DecidableEq l]
theorem solution (A : symplecticGroup l S) :
    (symplecticGroupMap l f A).1 = A.1.map f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold symplecticGroupMap; try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
