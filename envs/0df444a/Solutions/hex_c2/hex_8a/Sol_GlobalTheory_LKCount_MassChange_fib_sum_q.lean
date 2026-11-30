-- Prove2me | solution 1 for GlobalTheory.LKCount.MassChange.fib_sum_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:25.448153+00:00
-- url     : https://prove2.me/submissions/e2a80f27-4585-4d1a-add1-6b2d2f802df4

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.MassChange
open Formalism.L2.SG.Pf.StabilizerMassQuotient
namespace GlobalTheory.LKCount.MassChange
theorem _root_.solution (S X : Type*) [Group S] [MulAction S X] [Finite S] [Finite X]
    [Fintype (Quotient (MulAction.orbitRel S X))] :
    ∑ O : Quotient (MulAction.orbitRel S X), ((Nat.card (MulAction.stabilizer S O.out) : ℕ) : ℚ)⁻¹ =
      (Nat.card X : ℚ) / Nat.card S := by
  have key : ∀ O : Quotient (MulAction.orbitRel S X),
      ((Nat.card (MulAction.stabilizer S O.out) : ℕ) : ℚ)⁻¹ =
        (Nat.card (MulAction.orbit S O.out) : ℚ) / Nat.card S := by
    intro O
    have h : Nat.card (MulAction.stabilizer S O.out) * Nat.card (MulAction.orbit S O.out) = Nat.card S := by
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index]
    have hs : (Nat.card (MulAction.stabilizer S O.out) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer S O.out)).ne'
    haveI : Nonempty (MulAction.orbit S O.out) := ⟨⟨O.out, MulAction.mem_orbit_self _⟩⟩
    have ho : (Nat.card (MulAction.orbit S O.out) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := MulAction.orbit S O.out)).ne'
    rw [← h, Nat.cast_mul]
    field_simp
  simp_rw [key, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  congr 2
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits S X), Nat.card_sigma]
end GlobalTheory.LKCount.MassChange
