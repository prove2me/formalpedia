-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_pow_mem_4a8e2710d7d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:14:10.641131+00:00
-- url     : https://prove2.me/submissions/11ee8738-1d30-4c02-8fcc-e00278c91ddc

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Theorems.hex_69.hex_56.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_spike_apply_9e57929923b8
import Theorems.hex_98.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_spike_d6544e3e704f
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
theorem _root_.solution {S : Set (MRingOver ℂ ι)} {G : MRingOver ℂ ι}
    (hcone : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (∀ s ∈ S, eval z s = 0) → eval z G ≠ 0) :
    ∃ r : ℕ, ∀ c : (∀ k, ι k), monomial (spike c (fun _ => r)) (1 : ℂ) ∈ Ideal.span (insert G S) := by
  classical
  have key : ∀ c : (∀ k, ι k), ∃ n : ℕ,
      (monomial (spike c (fun _ => 1)) (1 : ℂ)) ^ n ∈ Ideal.span (insert G S) := by
    intro c
    have hmem : monomial (spike c (fun _ => 1)) (1 : ℂ) ∈
        vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span (insert G S))) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [mem_zeroLocus_iff] at hx
      have hxJ : ∀ p ∈ Ideal.span (insert G S), eval x p = 0 := fun p hp => by
        simpa [coe_aeval_eq_eval] using hx p hp
      have hG := hxJ G (Ideal.subset_span (Set.mem_insert _ _))
      have hS : ∀ s ∈ S, eval x s = 0 := fun s hs =>
        hxJ s (Ideal.subset_span (Set.mem_insert_of_mem _ hs))
      have hnc : ¬ ∀ k, ∃ i, x ⟨k, i⟩ ≠ 0 := fun hc => hcone x hc hS hG
      push_neg at hnc
      obtain ⟨k, hk⟩ := hnc
      have h0 : eval x (monomial (spike c (fun _ => 1)) (1 : ℂ)) = 0 := by
        rw [eval_spike]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      simpa [coe_aeval_eq_eval] using h0
    rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
    exact hmem
  choose n hn using key
  refine ⟨∑ c, n c, fun c => ?_⟩
  have hle : n c ≤ ∑ c, n c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  have heq : monomial (spike c (fun _ => ∑ c, n c)) (1 : ℂ) =
      (monomial (spike c (fun _ => 1)) 1) ^ n c * (monomial (spike c (fun _ => 1)) 1) ^ (∑ c, n c - n c) := by
    have hexp : (∑ c, n c) • spike c (fun _ => 1) = spike c (fun _ => ∑ c, n c) := by
      ext p
      rw [Finsupp.smul_apply, spike_apply, spike_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [← pow_add, Nat.add_sub_cancel' hle, monomial_pow, one_pow, hexp]
  rw [heq]
  exact Ideal.mul_mem_right _ _ (hn c)
end GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
