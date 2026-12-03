-- Prove2me | solution 1 for GlobalTheory.MemLoc.TateTwist.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:50:06.68555+00:00
-- url     : https://prove2.me/submissions/81ecfac3-d840-43e4-acb6-533af1cee2a9

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AxSenTateComplexPadicFixedClosure
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_MemLoc_TateTwist_pow_mem_Fz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TateTwist
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.TateTwist
theorem _root_.solution (z : Om l) (N : ℕ) (y : Om l) (hy : y ∈ Fz z) :
    ∃ b ∈ Fz (z ^ N), ∃ w ∈ Vz z N, y = b + w := by
  have hz : IsAlgebraic ℚ_[l] z := Algebra.IsAlgebraic.isAlgebraic z
  have hy' : y ∈ Algebra.adjoin ℚ_[l] {z} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz]
    exact hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  clear hy
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, w, hw, h⟩ := hp
    obtain ⟨b, hb, v, hv, h'⟩ := hq
    refine ⟨a + b, add_mem ha hb, w + v, add_mem hw hv, ?_⟩
    rw [map_add, h, h']
    ring
  | monomial k c =>
    have e : (Polynomial.aeval z : Polynomial ℚ_[l] →ₐ[ℚ_[l]] Om l).toRingHom (Polynomial.monomial k c)
        = algebraMap _ _ c * z ^ k := Polynomial.aeval_monomial z
    rw [e]
    by_cases hk : N ∣ k
    · obtain ⟨q, rfl⟩ := hk
      refine ⟨_, ?_, 0, zero_mem _, (add_zero _).symm⟩
      rw [pow_mul]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem_Fz _ _)
    · refine ⟨0, zero_mem _, _, ?_, (zero_add _).symm⟩
      exact (Vz z N).smul_mem ⟨_, IntermediateField.algebraMap_mem _ c⟩
        (Submodule.subset_span ⟨k, hk, rfl⟩)
end GlobalTheory.MemLoc.TateTwist
