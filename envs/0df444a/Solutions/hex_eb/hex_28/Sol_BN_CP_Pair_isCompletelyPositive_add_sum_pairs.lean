-- Prove2me | solution 1 for BN.CP.Pair.isCompletelyPositive_add_sum_pairs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:25:31.232666+00:00
-- url     : https://prove2.me/submissions/40235172-02aa-45f3-b0a5-b28091fe54d1

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_5c.hex_b1.Thm_BN_CP_Pair_IsCompletelyPositive_add_smul_sub_single
import Theorems.hex_ac.hex_08.Thm_BN_CP_Pair_mem_offDiagLt
import Theorems.hex_7a.hex_a9.Thm_BN_CP_Pair_eq_of_lt_pair
import Theorems.hex_1a.hex_76.Thm_BN_CP_Pair_weightedLaplacian_sum_apply_of_ne
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]
namespace BN
theorem _root_.solution {C : Matrix n n ℝ} (hC : IsCompletelyPositive C)
    (ℓ : n → n → ℝ) (s : Finset (n × n)) (hs : s ⊆ offDiagLt)
    (hℓ : ∀ p ∈ s, 0 ≤ ℓ p.1 p.2) (hslack : ∀ p ∈ s, ℓ p.1 p.2 ≤ C p.1 p.2) :
    IsCompletelyPositive
      (C + ∑ p ∈ s, ℓ p.1 p.2 • vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)) := by
  revert hℓ hslack hs
  refine s.induction_on ?empty ?insert
  · intro _ _ _
    simpa using hC
  · intro p s hps ih hs hℓ hslack
    have hp : p ∈ offDiagLt := hs (Finset.mem_insert_self _ _)
    have hplt : p.1 < p.2 := mem_offDiagLt.1 hp
    have hpne : p.1 ≠ p.2 := hplt.ne
    have hs' : s ⊆ offDiagLt := (Finset.subset_insert p s).trans hs
    have hℓ' : ∀ q ∈ s, 0 ≤ ℓ q.1 q.2 := fun q hq => hℓ q (Finset.mem_insert_of_mem hq)
    have hslack' : ∀ q ∈ s, ℓ q.1 q.2 ≤ C q.1 q.2 :=
      fun q hq => hslack q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hps, add_comm (ℓ p.1 p.2 • _), ← add_assoc]
    refine (ih hs' hℓ' hslack').add_smul_sub_single hpne (hℓ p (Finset.mem_insert_self _ _)) ?_
    have hcur :
        (C + ∑ q ∈ s, ℓ q.1 q.2 • vecMulVec (e q.1 - e q.2) (e q.1 - e q.2)) p.1 p.2 =
          C p.1 p.2 := by
      simp only [Matrix.add_apply]
      have : (∑ q ∈ s, ℓ q.1 q.2 • vecMulVec (e q.1 - e q.2) (e q.1 - e q.2)) p.1 p.2 = 0 := by
        refine weightedLaplacian_sum_apply_of_ne s hs' ℓ hpne fun q hq hpair => ?_
        have hqlt : q.1 < q.2 := mem_offDiagLt.1 (hs' hq)
        have := eq_of_lt_pair hqlt hplt hpair
        exact hps (by simpa [Prod.ext_iff.mpr this] using hq)
      simp [this]
    simpa [hcur] using hslack p (Finset.mem_insert_self _ _)
end BN
