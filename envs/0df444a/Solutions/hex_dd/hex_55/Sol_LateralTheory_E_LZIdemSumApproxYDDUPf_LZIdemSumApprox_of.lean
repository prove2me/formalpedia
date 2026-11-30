-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.LZIdemSumApprox_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:52.73927+00:00
-- url     : https://prove2.me/submissions/28e812a1-145b-4a9a-972c-23fd44841d89

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
import Theorems.hex_80.hex_11.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_smul_wit
import Theorems.hex_cd.hex_2b.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_approx_base
import Theorems.hex_19.hex_0f.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_adj_nf
import Theorems.hex_36.hex_fb.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_int_wit
import Theorems.hex_d7.hex_90.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_adj_sub
import Theorems.hex_db.hex_73.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_mS_sub
import Theorems.hex_cb.hex_c3.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_list_mem
import Theorems.hex_fc.hex_61.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_int_adj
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
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
open Classical
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
theorem _root_.solution : LateralTheory.E.IdempotentLiftingAlt.LZIdemSumApprox := by
  intro hN A _ _ K _ _ B C t hc e f hp
  obtain ⟨heB, hfC, hee, hff, hef⟩ := hp
  have ht0 : t ≠ 0 := hc.ne
  obtain ⟨l1, hl1, hs1⟩ := smul_wit _ _ hee
  obtain ⟨l2, hl2, hs2⟩ := smul_wit _ _ hff
  obtain ⟨l3, hl3, hs3⟩ := smul_wit _ _ hef
  have hDB : ∀ d : K, ∃ b : K, ∃ n : ℕ, d ∈ AdjoinInv B t → b ∈ B ∧ d = b * t⁻¹ ^ n := by
    intro d
    by_cases hd : d ∈ AdjoinInv B t
    · obtain ⟨b, hb, n, hbn⟩ := adj_nf B t⁻¹ (inv_ne_zero ht0) (by rw [inv_inv]; exact hc.tB) hd
      exact ⟨b, n, fun _ => ⟨hb, hbn⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hd⟩
  choose nb nn hnb using hDB
  have hDC : ∀ d : K, ∃ c : K, ∃ n : ℕ, d ∈ AdjoinInv B t → c ∈ C ∧ d = c * t ^ n := by
    intro d
    by_cases hd : d ∈ AdjoinInv B t
    · rw [hc.glue] at hd
      obtain ⟨c, hc', n, hcn⟩ := adj_nf C t ht0 hc.tC hd
      exact ⟨c, n, fun _ => ⟨hc', hcn⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hd⟩
  choose nc mc hnc using hDC
  have hBD : ∀ b ∈ B, b ∈ AdjoinInv B t := fun b hb => Algebra.subset_adjoin (Or.inl hb)
  have hCD : ∀ c ∈ C, c ∈ AdjoinInv B t := fun c hc' => by
    rw [hc.glue]; exact Algebra.subset_adjoin (Or.inl hc')
  let Bc : List K := e :: (l1.map Prod.snd ++ l3.map (fun p => nb p.2))
  let Cc : List K := f :: l2.map Prod.snd
  let LB : List K := t :: (Bc ++ Cc.map nb)
  let LC : List K := t⁻¹ :: (Cc ++ Bc.map nc)
  have hBc : ∀ x ∈ Bc, x ∈ B := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact heB
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hl1 p hp).2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hnb p.2 (hl3 p hp).2).1
  have hCc : ∀ x ∈ Cc, x ∈ C := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hfC
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hl2 p hp).2
  have hLB : ∀ x ∈ LB, x ∈ B := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc.tB
    rcases List.mem_append.mp hx with hx | hx
    · exact hBc x hx
    · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
      exact (hnb c (hCD c (hCc c hcm))).1
  have hLC : ∀ x ∈ LC, x ∈ C := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc.tC
    rcases List.mem_append.mp hx with hx | hx
    · exact hCc x hx
    · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hx
      exact (hnc b (hBD b (hBc b hbm))).1
  have hIB : ∀ s : K, ∃ T : Set A, T.Finite ∧ (s ∈ B → ∀ (A' : Type) [CommRing A'] [Algebra A' K]
      (φ : A' →+* A), algebraMap A' K = (algebraMap A K).comp φ → T ⊆ Set.range φ →
      IsIntegral (Algebra.adjoin A' {t}) s) := by
    intro s
    by_cases hs : s ∈ B
    · obtain ⟨T, hT, hT'⟩ := int_wit t s (hc.intB s hs)
      exact ⟨T, hT, fun _ => hT'⟩
    · exact ⟨∅, Set.finite_empty, fun h' => absurd h' hs⟩
  choose TB hTBf hTB using hIB
  have hIC : ∀ s : K, ∃ T : Set A, T.Finite ∧ (s ∈ C → ∀ (A' : Type) [CommRing A'] [Algebra A' K]
      (φ : A' →+* A), algebraMap A' K = (algebraMap A K).comp φ → T ⊆ Set.range φ →
      IsIntegral (Algebra.adjoin A' {t⁻¹}) s) := by
    intro s
    by_cases hs : s ∈ C
    · obtain ⟨T, hT, hT'⟩ := int_wit t⁻¹ s (hc.intC s hs)
      exact ⟨T, hT, fun _ => hT'⟩
    · exact ⟨∅, Set.finite_empty, fun h' => absurd h' hs⟩
  choose TC hTCf hTC using hIC
  let TA : Set A := ((⋃ s ∈ {x | x ∈ LB}, TB s) ∪ (⋃ s ∈ {x | x ∈ LC}, TC s)) ∪
    {a | a ∈ (l1 ++ l2 ++ l3).map Prod.fst}
  have hTA : TA.Finite := by
    refine Set.Finite.union (Set.Finite.union ?_ ?_) (List.finite_toSet _)
    · exact Set.Finite.biUnion (List.finite_toSet _) (fun s _ => hTBf s)
    · exact Set.Finite.biUnion (List.finite_toSet _) (fun s _ => hTCf s)
  obtain ⟨A', _, _, _, φ, hlift, hmax⟩ := approx_base TA hTA
  letI : Algebra A' K := ((algebraMap A K).comp φ).toAlgebra
  have hφ : algebraMap A' K = (algebraMap A K).comp φ := rfl
  have sa : ∀ {s : Set K} {x : K}, x ∈ s → x ∈ Algebra.adjoin A' s := fun h => Algebra.subset_adjoin h
  have hrange : TA ⊆ Set.range φ := fun a ha => by
    obtain ⟨a', h1, _⟩ := hlift a ha
    exact ⟨a', h1⟩
  have hcoef : ∀ p ∈ l1 ++ l2 ++ l3, p.1 ∈ IsLocalRing.maximalIdeal A →
      ∃ a' ∈ IsLocalRing.maximalIdeal A', φ a' = p.1 := by
    intro p hp hm
    obtain ⟨a', h1, h2⟩ := hlift p.1 (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    exact ⟨a', h2 hm, h1⟩
  let B' : Subalgebra A' K := Algebra.adjoin A' (LB.toFinset : Set K)
  let C' : Subalgebra A' K := Algebra.adjoin A' (LC.toFinset : Set K)
  have memB' : ∀ x ∈ LB, x ∈ B' := fun x hx => Algebra.subset_adjoin (by simpa using hx)
  have memC' : ∀ x ∈ LC, x ∈ C' := fun x hx => Algebra.subset_adjoin (by simpa using hx)
  have hB'B : ∀ x ∈ B', x ∈ B := adj_sub φ hφ B _ (fun x hx => hLB x (by simpa using hx))
  have hC'C : ∀ x ∈ C', x ∈ C := adj_sub φ hφ C _ (fun x hx => hLC x (by simpa using hx))
  have hchart : Charts B' C' t := by
    refine ⟨ht0, memB' t (List.mem_cons.mpr (Or.inl rfl)), memC' t⁻¹ (List.mem_cons.mpr (Or.inl rfl)),
      ?_, ?_, ?_⟩
    · refine int_adj _ _ (fun s hs => ?_)
      have hs' : s ∈ LB := by simpa using hs
      exact hTB s (hLB s hs') A' φ hφ
        (fun a ha => hrange (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨s, hs', ha⟩))))
    · refine int_adj _ _ (fun s hs => ?_)
      have hs' : s ∈ LC := by simpa using hs
      exact hTC s (hLC s hs') A' φ hφ
        (fun a ha => hrange (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨s, hs', ha⟩))))
    · show Algebra.adjoin A' ((B' : Set K) ∪ {t⁻¹}) = Algebra.adjoin A' ((C' : Set K) ∪ {t})
      apply le_antisymm
      · apply Algebra.adjoin_le
        rintro x (hx | hx)
        · refine (Algebra.adjoin_le ?_ : B' ≤ _) hx
          intro y hy
          have hy' : y ∈ LB := by simpa using hy
          rcases List.mem_cons.mp hy' with rfl | hy'
          · exact sa (Or.inr rfl)
          rcases List.mem_append.mp hy' with hy' | hy'
          · obtain ⟨_, h2⟩ := hnc y (hBD y (hBc y hy'))
            rw [h2]
            exact mul_mem (sa (Or.inl (memC' _
              (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y, hy', rfl⟩))))))))
              (pow_mem (sa (Or.inr rfl)) _)
          · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hy'
            obtain ⟨_, h2⟩ := hnb c (hCD c (hCc c hcm))
            have key : c * t ^ nn c = nb c := by
              calc c * t ^ nn c = (nb c * t⁻¹ ^ nn c) * t ^ nn c := by rw [← h2]
                _ = nb c := by rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht0), mul_one]
            rw [← key]
            exact mul_mem (sa (Or.inl (memC' _
              (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hcm)))))))
              (pow_mem (sa (Or.inr rfl)) _)
        · rw [Set.mem_singleton_iff.mp hx]
          exact sa (Or.inl (memC' _ (List.mem_cons.mpr (Or.inl rfl))))
      · apply Algebra.adjoin_le
        rintro x (hx | hx)
        · refine (Algebra.adjoin_le ?_ : C' ≤ _) hx
          intro y hy
          have hy' : y ∈ LC := by simpa using hy
          rcases List.mem_cons.mp hy' with rfl | hy'
          · exact sa (Or.inr rfl)
          rcases List.mem_append.mp hy' with hy' | hy'
          · obtain ⟨_, h2⟩ := hnb y (hCD y (hCc y hy'))
            rw [h2]
            exact mul_mem (sa (Or.inl (memB' _
              (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y, hy', rfl⟩))))))))
              (pow_mem (sa (Or.inr rfl)) _)
          · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hy'
            obtain ⟨_, h2⟩ := hnc b (hBD b (hBc b hbm))
            have key : b * t⁻¹ ^ mc b = nc b := by
              calc b * t⁻¹ ^ mc b = (nc b * t ^ mc b) * t⁻¹ ^ mc b := by rw [← h2]
                _ = nc b := by rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), mul_one]
            rw [← key]
            exact mul_mem (sa (Or.inl (memB' _
              (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hbm)))))))
              (pow_mem (sa (Or.inr rfl)) _)
        · rw [Set.mem_singleton_iff.mp hx]
          exact sa (Or.inl (memB' _ (List.mem_cons.mpr (Or.inl rfl))))
  have inBc : ∀ x ∈ Bc, x ∈ LB := fun x hx => List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hx)))
  have inCc : ∀ x ∈ Cc, x ∈ LC := fun x hx => List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hx)))
  have hpair : IdemPair B' C' t e f := by
    refine ⟨memB' e (inBc e (List.mem_cons.mpr (Or.inl rfl))),
      memC' f (inCc f (List.mem_cons.mpr (Or.inl rfl))), ?_, ?_, ?_⟩
    · rw [hs1]
      exact list_mem φ hφ l1 (Subalgebra.toSubmodule B')
        (fun p hp => hcoef p (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp)))) (hl1 p hp).1)
        (fun p hp => memB' _ (inBc _ (List.mem_cons.mpr (Or.inr (List.mem_append.mpr
          (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)))))))
    · rw [hs2]
      exact list_mem φ hφ l2 (Subalgebra.toSubmodule C')
        (fun p hp => hcoef p (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hp)))) (hl2 p hp).1)
        (fun p hp => memC' _ (inCc _ (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)))))
    · rw [hs3]
      refine list_mem φ hφ l3 (Subalgebra.toSubmodule (AdjoinInv B' t))
        (fun p hp => hcoef p (List.mem_append.mpr (Or.inr hp)) (hl3 p hp).1) (fun p hp => ?_)
      show p.2 ∈ AdjoinInv B' t
      rw [(hnb p.2 (hl3 p hp).2).2]
      exact mul_mem (sa (Or.inl (memB' _ (inBc _
        (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)))))))))
        (pow_mem (sa (Or.inr rfl)) _)
  have hres := hN A' K B' C' t hchart (Subalgebra.fg_adjoin_finset _) (Subalgebra.fg_adjoin_finset _) e f hpair
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hres
  rw [← hyz]
  exact Submodule.add_mem_sup (mS_sub φ hφ hmax B' B hB'B y hy) (mS_sub φ hφ hmax C' C hC'C z hz)
end LateralTheory.E.LZIdemSumApproxYDDUPf
