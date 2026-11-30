-- Prove2me | solution 1 for GlobalTheory.SteinFibre.genericPoint_mem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:40:17.27407+00:00
-- url     : https://prove2.me/submissions/228ce3ce-2526-4914-8ff3-8c9f434e0472

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFinite
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (t : Γ(X, ⊤)) (ht : t ≠ 0) :
    genericPoint X ∈ X.basicOpen t := by
  rw [X.mem_basicOpen t _ trivial]
  have hne : X.presheaf.germ ⊤ (genericPoint X) trivial t ≠ 0 := by
    intro h0
    apply ht
    exact germ_injective_of_isIntegral X (U := ⊤) (genericPoint X) trivial (h0.trans (map_zero _).symm)
  exact (isUnit_iff_ne_zero (G₀ := X.functionField)).2 hne
end GlobalTheory.SteinFibre
