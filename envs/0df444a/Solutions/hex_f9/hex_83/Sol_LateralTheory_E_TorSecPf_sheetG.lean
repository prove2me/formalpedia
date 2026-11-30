-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.sheetG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:34.545892+00:00
-- url     : https://prove2.me/submissions/0eef97c3-3331-4cb9-bacc-99b9a29f608d

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_d4.hex_1a.Thm_LateralTheory_E_TorSecPf_killG
import Theorems.hex_b4.hex_ec.Thm_LateralTheory_E_TorSecPf_idem_family
import Theorems.hex_ec.hex_27.Thm_LateralTheory_E_TorSecPf_uniformG
import Theorems.hex_65.hex_73.Thm_LateralTheory_E_TorSecPf_coe_sum_tor
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (s : Tor f g hε →+* S) (hs : ∀ a, s (torMap f g hε a) = a) :
    ∃ δ : ZMod q → Localization.Away g, CompleteOrthogonalIdempotents δ ∧
      ∀ (x : Tor f g hε) m, algebraMap S _ (s x) * δ m = (x : Amb f g q).2 m * δ m := by
  classical
  obtain ⟨N, t, ht⟩ := uniformG hε (f := f) (g := g)
  have hs' : ∀ x : Tor f g hε, (x : Amb f g q).2 = 0 → algebraMap S (Localization.Away g) (s x) = 0 := killG hε s hs
  obtain ⟨δ, hδ, hσ⟩ := idem_family (algebraMap S (Localization.Away g) g) (IsLocalization.Away.algebraMap_isUnit g) N
    (fun k => algebraMap S _ (s (t k)))
    (fun k => by
      have := hs' (t k * t k - torMap f g hε (g ^ N) * t k) (by
        show (t k : Amb f g q).2 * (t k : Amb f g q).2 - (fun _ => algebraMap S _ (g ^ N)) * (t k : Amb f g q).2 = 0
        rw [ht k]; funext i; by_cases h : i = k <;> simp [Pi.single_apply, h])
      rw [map_sub, map_mul, map_mul, hs, map_sub, map_mul, map_mul, map_pow, sub_eq_zero] at this
      exact this)
    (fun j k hjk => by
      have := hs' (t j * t k) (by
        show (t j : Amb f g q).2 * (t k : Amb f g q).2 = 0
        rw [ht j, ht k]; funext i
        by_cases h : i = j
        · subst h; simp [Pi.single_apply, hjk]
        · simp [Pi.single_apply, h])
      rwa [map_mul, map_mul] at this)
    (by
      have := hs' (∑ k, t k - torMap f g hε (g ^ N)) (by
        show ((∑ k, t k : Tor f g hε) : Amb f g q).2 - (fun _ => algebraMap S _ (g ^ N)) = 0
        rw [coe_sum_tor, Prod.snd_sum]; simp only [ht]; funext i
        simp [Finset.sum_apply, Pi.single_apply])
      rw [map_sub, hs, map_sub, map_sum, map_sum, map_pow, sub_eq_zero] at this
      exact this)
  refine ⟨δ, hδ, fun x m => ?_⟩
  obtain ⟨j, b, hb⟩ := IsLocalization.Away.surj g ((x : Amb f g q).2 m)
  have e1 := hs' (torMap f g hε (g ^ j) * x * t m - torMap f g hε b * t m) (by
    show (fun _ => algebraMap S _ (g ^ j)) * (x : Amb f g q).2 * (t m : Amb f g q).2
      - (fun _ => algebraMap S _ b) * (t m : Amb f g q).2 = 0
    rw [ht m]; funext i
    by_cases h : i = m
    · subst h; simp only [Pi.sub_apply, Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply, map_pow, ← hb]; ring
    · simp [Pi.single_apply, h])
  simp only [map_sub, map_mul, hs, map_pow] at e1
  rw [hσ m] at e1
  have hu : IsUnit (algebraMap S (Localization.Away g) g ^ j * algebraMap S (Localization.Away g) g ^ N) :=
    ((IsLocalization.Away.algebraMap_isUnit g).pow j).mul ((IsLocalization.Away.algebraMap_isUnit g).pow N)
  apply hu.mul_left_cancel
  linear_combination e1 - (algebraMap S (Localization.Away g) g ^ N * δ m) * hb
end LateralTheory.E.TorSecPf
