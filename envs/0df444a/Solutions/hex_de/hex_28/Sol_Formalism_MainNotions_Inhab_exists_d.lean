-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.exists_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:03:09.351185+00:00
-- url     : https://prove2.me/submissions/a3dc4f5c-f61a-4a97-85c2-88f3f8cc4b5e

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Theorems.hex_0e.hex_83.Thm_Formalism_MainNotions_Inhab_oddProd_odd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (B N : ℕ) : ∃ d : ℕ, N < d ∧ d.Prime ∧ d % 16 = 7 ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → jacobiSym (-(d : ℤ)) p = 1 := by
  set P : ℕ := ∏ i ∈ Finset.range B, (2 * i + 1) with hP
  have hodd : Odd P := oddProd_odd B
  have hP0 : P ≠ 0 := by rintro h; rw [h] at hodd; exact absurd hodd (by decide)
  have hco : IsCoprime (8 * (P : ℤ) - 1) ((16 * P : ℕ) : ℤ) :=
    ⟨-(8 * (P : ℤ) + 1), 4 * P, by push_cast; ring⟩
  obtain ⟨d, hdN, hdp, hd⟩ := Nat.forall_exists_prime_gt_and_zmodEq N (q := 16 * P)
    (a := 8 * (P : ℤ) - 1) (by omega) hco
  obtain ⟨c, hc⟩ := hd.symm.dvd
  push_cast at hc
  obtain ⟨s, hs⟩ := hodd
  refine ⟨d, hdN, hdp, ?_, fun p hp h2 hB => ?_⟩
  · have h1 : (d : ℤ) = 16 * (s + P * c) + 7 := by
      have : (P : ℤ) = 2 * s + 1 := by exact_mod_cast hs
      linear_combination hc + 8 * this
    omega
  · obtain ⟨i, hi⟩ := hp.odd_of_ne_two h2
    have hdv : p ∣ P := by
      rw [hi]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
    obtain ⟨e, he⟩ := hdv
    have he' : (P : ℤ) = p * e := by exact_mod_cast he
    have : (-(d : ℤ)) % p = 1 % p := by
      have h3 : (-(d : ℤ)) = 1 + p * (-(8 * e) - 16 * e * c) := by
        linear_combination (-1 : ℤ) * hc + (-8 - 16 * c) * he'
      rw [h3, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' this, jacobiSym.one_left]
end Formalism.MainNotions.Inhab
