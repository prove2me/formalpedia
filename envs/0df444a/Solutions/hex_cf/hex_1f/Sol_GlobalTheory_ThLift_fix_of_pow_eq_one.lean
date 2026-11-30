-- Prove2me | solution 1 for GlobalTheory.ThLift.fix_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:13.034192+00:00
-- url     : https://prove2.me/submissions/183ca035-7f50-4247-9e77-ff2d6b61f8ff

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution {Ω K : Type} [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra Ω K] {m : ℕ} (hm : m ≠ 0) {x : K}
    (hx : x ^ m = 1) (τ : K ≃ₐ[Ω] K) : τ x = x := by
  have hi : IsIntegral Ω x := IsIntegral.of_pow (Nat.pos_of_ne_zero hm) (by rw [hx]; exact isIntegral_one)
  obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one Ω x
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hi))
  exact τ.commutes a
end GlobalTheory.ThLift
