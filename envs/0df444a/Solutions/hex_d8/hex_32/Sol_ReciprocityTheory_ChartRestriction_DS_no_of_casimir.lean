-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.no_of_casimir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:32:38.504454+00:00
-- url     : https://prove2.me/submissions/1ed41470-a943-4bd0-888d-384ddd8eead8

import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c0.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchForm
import Theorems.hex_84.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_genSub
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_genSub
import Theorems.hex_e5.hex_bc.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_DS_nsq_root_da10e168d3dff856
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_numRho_cardR
import Theorems.hex_99.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_sch_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section SchForm
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
private theorem sum_pairs_sub_eq_sum_mul_count_diff (P : Fin n → Fin n → Prop) [DecidableRel P]
    (hP : ∀ c d, P c d ↔ P d c) (ν : Fin n → ℝ) :
    ∑ c, ∑ d, (if c < d ∧ P c d then ν c - ν d else 0) =
      ∑ c, ν c * ((∑ d, if c < d ∧ P c d then (1 : ℝ) else 0) -
        ∑ d, if d < c ∧ P c d then (1 : ℝ) else 0) := by
  have h1 : ∀ c d, (if c < d ∧ P c d then ν c - ν d else 0) =
      (if c < d ∧ P c d then ν c else 0) - (if c < d ∧ P c d then ν d else 0) := by
    intro c d
    split_ifs <;> ring
  simp only [h1, Finset.sum_sub_distrib]
  have h2 : ∑ c, ∑ d, (if c < d ∧ P c d then ν d else 0) =
      ∑ c, ∑ d, (if d < c ∧ P c d then ν c else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
    by_cases hdc : d < c
    · by_cases hp : P c d
      · rw [if_pos ⟨hdc, (hP c d).mp hp⟩, if_pos ⟨hdc, hp⟩]
      · rw [if_neg (fun h => hp ((hP c d).mpr h.2)), if_neg (fun h => hp h.2)]
    · rw [if_neg (fun h => hdc h.1), if_neg (fun h => hdc h.1)]
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun d _ => ?_) <;> split_ifs <;> ring
private theorem sum_pairs_eq_casValK (μ : Fin n → ℝ) :
    ∑ a, ∑ b, ((if a = b then μ a ^ 2 else 0) + (if a < b ∧ ε b = ε a then μ a - μ b else 0)) =
      casValK ε μ := by
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sum_pairs_sub_eq_sum_mul_count_diff (fun c d => ε d = ε c) (fun c d => eq_comm) μ]
  simp only [casValK, nsq, dot, Pi.add_apply, rhoC, numRho_cardR]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring
private theorem sum_opposite_sign_pairs_eq_neg_two_dot_rhoN (ν : Fin n → ℝ) :
    ∑ c, ∑ d, (if d < c ∧ ε d ≠ ε c then ν c - ν d else 0) = -(2 * dot ν (rhoN ε)) := by
  have hsw : ∑ c, ∑ d, (if d < c ∧ ε d ≠ ε c then ν c - ν d else 0) =
      -(∑ c, ∑ d, (if c < d ∧ ε d ≠ ε c then ν c - ν d else 0)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases h1 : c < d
    · by_cases h2 : ε d = ε c
      · rw [if_neg (fun h => h.2 h2.symm), if_neg (fun h => h.2 h2), neg_zero]
      · rw [if_pos ⟨h1, fun h => h2 h.symm⟩, if_pos ⟨h1, h2⟩]
        ring
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), neg_zero]
  rw [hsw, sum_pairs_sub_eq_sum_mul_count_diff (fun c d => ε d ≠ ε c)
    (fun c d => ⟨fun h e => h e.symm, fun h e => h e.symm⟩) ν]
  simp only [dot, rhoN, numRho_cardR, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring
private theorem rho_eq_rhoC_add_rhoN' (ε : Fin n → Bool) (c : Fin n) : rho n c = rhoC ε c + rhoN ε c := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun d : Fin n => c < d)) (fun d => ε d = ε c)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun d : Fin n => d < c)) (fun d => ε d = ε c)
  simp only [Finset.filter_filter] at h1 h2
  have h3 : (Finset.univ.filter (fun d : Fin n => c < d)).card = n - 1 - c := by
    rw [← Fin.card_Ioi]
    congr 1
    ext d
    simp
  have h4 : (Finset.univ.filter (fun d : Fin n => d < c)).card = c := by
    rw [← Fin.card_Iio]
    congr 1
    ext d
    simp
  rw [h3] at h1
  rw [h4] at h2
  have hc : (c : ℕ) < n := c.2
  have e1 : ((n - 1 - (c : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 - c := by
    rw [Nat.cast_sub (by omega : (c : ℕ) ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have h1' := congrArg (Nat.cast : ℕ → ℝ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℝ) h2
  rw [e1] at h1'
  push_cast at h1' h2'
  simp only [rho, rhoC, rhoN, ne_eq]
  linarith
end SchForm
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v) (hgap : StdGap ε lam) :
    ∀ a b : Fin n, a < b → ε a ≠ ε b → ∀ w ∈ layer ε E V 1,
      IsKHWVec ε E (lowK ε lam - root a b) w → w = 0 := by
  classical
  intro a b hab hε w hw hkhw
  by_contra hw0
  have hcas : casimir E w = (casVal lam : ℂ) • w := casimir_genSub hE hc w (layer_le_genSub 1 hw)
  set ν := lowK ε lam - root a b with hνdef
  have hsm : ∀ r : ℝ, RCLike.re (inner ℂ ((r : ℂ) • w) w) = r * ‖w‖ ^ 2 := by
    intro r
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hneg : ∀ c d, ε c ≠ ε d → RCLike.re (inner ℂ (E c d (E d c w)) w) = -‖E d c w‖ ^ 2 := by
    intro c d hcd
    rw [hU c d, adjSign, if_neg hcd, neg_one_mul, map_neg, inner_self_eq_norm_sq]
  have hcomm : ∀ c d, E c d (E d c w) = E d c (E c d w) + ((ν c - ν d : ℝ) : ℂ) • w := by
    intro c d
    have h := congrArg (fun T : Module.End ℂ M => T w) (hE c d d c)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, if_true] at h
    rw [hkhw.1 c, hkhw.1 d] at h
    rw [Complex.ofReal_sub, sub_smul, ← h]
    abel
  have hbd : ∀ c d, RCLike.re (inner ℂ (E c d (E d c w)) w) ≤
      ((if c = d then ν c ^ 2 else 0) + (if c < d ∧ ε d = ε c then ν c - ν d else 0) +
        (if d < c ∧ ε d ≠ ε c then ν c - ν d else 0)) * ‖w‖ ^ 2 := by
    intro c d
    rcases lt_trichotomy c d with hcd | rfl | hcd
    · by_cases hs : ε d = ε c
      · rw [hcomm c d, hkhw.2 c d hcd hs.symm, map_zero, zero_add, hsm,
          if_neg (ne_of_lt hcd), if_pos ⟨hcd, hs⟩, if_neg (fun h => lt_asymm hcd h.1)]
        simp
      · rw [hneg c d (fun h => hs h.symm), if_neg (ne_of_lt hcd), if_neg (fun h => hs h.2),
          if_neg (fun h => lt_asymm hcd h.1)]
        have := sq_nonneg ‖E d c w‖
        simp only [add_zero, zero_mul]
        linarith
    · rw [hkhw.1 c, map_smul, hkhw.1 c, smul_smul, if_pos rfl,
        if_neg (fun h => lt_irrefl c h.1), if_neg (fun h => lt_irrefl c h.1), ← Complex.ofReal_mul, hsm]
      simp [sq]
    · by_cases hs : ε d = ε c
      · rw [hkhw.2 d c hcd hs, map_zero, inner_zero_left, map_zero, if_neg (ne_of_gt hcd),
          if_neg (fun h => lt_asymm hcd h.1), if_neg (fun h => h.2 hs)]
        simp
      · rw [hcomm c d, inner_add_left, map_add, hneg d c hs, hsm, if_neg (ne_of_gt hcd),
          if_neg (fun h => lt_asymm hcd h.1), if_pos ⟨hcd, hs⟩]
        have := sq_nonneg ‖E c d w‖
        simp only [zero_add]
        linarith
  have hsumre : RCLike.re (inner ℂ (casimir E w) w) =
      ∑ c, ∑ d, RCLike.re (inner ℂ (E c d (E d c w)) w) := by
    simp only [casimir, LinearMap.sum_apply, Module.End.mul_apply, sum_inner, map_sum]
  have hT : ∑ c, ∑ d, ((if c = d then ν c ^ 2 else 0) + (if c < d ∧ ε d = ε c then ν c - ν d else 0) +
      (if d < c ∧ ε d ≠ ε c then ν c - ν d else 0)) = casValK ε ν - 2 * dot ν (rhoN ε) := by
    rw [← sum_pairs_eq_casValK ν, sub_eq_add_neg, ← sum_opposite_sign_pairs_eq_neg_two_dot_rhoN ν]
    simp only [Finset.sum_add_distrib]
  have hle : casVal lam * ‖w‖ ^ 2 ≤ (casValK ε ν - 2 * dot ν (rhoN ε)) * ‖w‖ ^ 2 := by
    rw [← hsm, ← hcas, hsumre, ← hT, Finset.sum_mul]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun d _ => hbd c d)
  have hpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw0) 2
  have hle' := le_of_mul_le_mul_right hle hpos
  have hgapab := sch_gap hgap hab hε
  have hnum : casValK ε ν - 2 * dot ν (rhoN ε) - casVal lam =
      nsq (root a b) - 2 * dot lam (root a b) + 4 * dot (rhoC ε) (rhoN ε) := by
    simp only [casValK, casVal, nsq, dot, hνdef, lowK, Pi.add_apply, Pi.sub_apply, rho_eq_rhoC_add_rhoN' ε]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  rw [nsq_root (ne_of_lt hab)] at hnum
  linarith
end ReciprocityTheory.ChartRestriction.DS
