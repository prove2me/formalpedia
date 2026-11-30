-- Prove2me | solution 1 for GlobalTheory.Honda.exists_even_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:57.468993+00:00
-- url     : https://prove2.me/submissions/bd0095aa-017a-4f61-a001-7dcd4ebe21c8

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_Honda_EvenType_cob_degree
import Theorems.hex_23.hex_b1.Thm_GlobalTheory_Honda_EvenType_eig_degree
import Theorems.hex_d2.hex_a2.Thm_GlobalTheory_Honda_EvenType_pow_cong_frob
import Theorems.hex_a2.hex_ae.Thm_GlobalTheory_Honda_EvenType_coeff_frobOp_ite
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_Honda_EvenType_cob_even_sum
import Theorems.hex_64.hex_c9.Thm_GlobalTheory_Honda_EvenType_eig_even_sum
import Theorems.hex_95.hex_81.Thm_GlobalTheory_Honda_EvenType_mulBy_low_coeff
import Theorems.hex_8a.hex_ad.Thm_GlobalTheory_Honda_EvenType_exists_triangular
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_dc.hex_08.Thm_GlobalTheory_T_lazard_binomial_norm_ultrametric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open EvenType
namespace GlobalTheory.Honda
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (l : ℕ) (σ : K →+* K), Unr K l σ → ∀ (f e : K⟦X⟧), IntLog f e → ∀ w : K, CoefLe 1 (Formalism.L2.Th1.C.mulBy f e w) → σ (σ w) = w → ‖σ w - w‖ = 1 → ∃ c : ℕ → K, (∀ j, ‖c j‖ ≤ 1) ∧ CoefLe ‖(l : K)‖ (C (l : K) * f - hondaSum (σ ^ 2) (l ^ 2) c f) := by
  intro K _ _ _ l σ hU f e hf w hw hσw hw1
  classical
  have hlp := hU.1
  have hl2 : 2 < l := hU.2.1
  have hl1 : ‖(l : K)‖ < 1 := hU.2.2.1
  have hf0 : coeff 0 f = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hf.1.1
  have hf1 : coeff 1 f = 1 := hf.1.2.1
  have hl0 : 0 < l := by omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ j, N j = l ^ (2 * j + 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → K⟦X⟧, ∀ k, Φ k = frobOp σ l (2 * k + 2) f := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → K, ∀ j, c j = (l : K) * coeff (N j) f -
      ∑ k ∈ Finset.range j, c k * coeff (N j) (Φ k) :=
    exists_triangular (fun j => (l : K) * coeff (N j) f) fun j k => coeff (N j) (Φ k)
  have hΦc : ∀ k m, coeff m (Φ k) = if N k ∣ m then (σ ^ (2 * k + 2)) (coeff (m / N k) f) else 0 :=
    fun k m => by rw [hN, hΦ]; exact coeff_frobOp_ite K σ l (2 * k + 2) f hl0 m
  have hΦlow : ∀ k m, m < N k → coeff m (Φ k) = 0 := by
    intro k m hm
    rw [hΦc, Nat.div_eq_of_lt hm, hf0, map_zero, ite_self]
  have hNmono : StrictMono N := fun a b hab => by
    rw [hN, hN]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hNgt : ∀ k, k + 2 < N k := fun k => by
    have := Nat.lt_pow_self (n := 2 * k + 2) (show 1 < l by omega)
    rw [hN]; omega
  have hΦtop : ∀ k, coeff (N k) (Φ k) = 1 := by
    intro k
    rw [hΦc, if_pos dvd_rfl, Nat.div_self (by have := hNgt k; omega), hf1, map_one]
  obtain ⟨G, hG⟩ : ∃ G, G = C (l : K) * f - hondaSum (σ ^ 2) (l ^ 2) c f := ⟨_, rfl⟩
  have hGc : ∀ m, coeff m G = (l : K) * coeff m f - ∑ j ∈ Finset.range m, c j * coeff m (Φ j) := by
    intro m
    rw [hG, map_sub, coeff_C_mul, hondaSum, coeff_mk]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hΦ, frobOp, frobOp, ← pow_mul, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by ring]
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → K, ∀ n k, d n k = if N k < n then c k else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → K⟦X⟧, ∀ n, H n = C (l : K) * f -
      ∑ k ∈ Finset.range n, C (d n k) * frobOp σ l (2 * k + 2) f := ⟨_, fun _ => rfl⟩
  have hHc : ∀ n m, coeff m (H n) =
      (l : K) * coeff m f - ∑ k ∈ Finset.range n, d n k * coeff m (Φ k) := by
    intro n m
    simp only [hH, hΦ, map_sub, map_sum, coeff_C_mul]
  have hlow : ∀ n m, m ≤ n → (∀ k, N k = n → m < n) → coeff m (H n) = coeff m G := by
    intro n m hmn hk'
    rw [hHc, hGc, Finset.sum_subset (Finset.range_mono hmn) (f := fun j => c j * coeff m (Φ j)) ?_]
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hd]
      split_ifs with hk
      · rfl
      · rw [hΦlow k m (by have := hk' k; omega), mul_zero, mul_zero]
    · intro j _ hj'
      rw [Finset.mem_range] at hj'
      rw [hΦlow j m (by have := hNgt j; omega), mul_zero]
  have htopH : ∀ j, c j = coeff (N j) (H (N j)) := by
    intro j
    rw [hc, hHc, ← Finset.sum_subset (Finset.range_mono (show j ≤ N j by have := hNgt j; omega))
      (f := fun k => d (N j) k * coeff (N j) (Φ k)) ?_]
    · congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hd, if_pos (hNmono (Finset.mem_range.mp hk))]
    · intro k _ hk'
      rw [Finset.mem_range, not_lt] at hk'
      rw [hd, if_neg (not_lt.mpr (hNmono.monotone hk')), zero_mul]
  have htopG : ∀ j, coeff (N j) G = 0 := by
    intro j
    rw [hGc, ← Finset.sum_subset (Finset.range_mono (show j + 1 ≤ N j by have := hNgt j; omega))
      (f := fun k => c k * coeff (N j) (Φ k)) ?_]
    · rw [Finset.sum_range_succ, hΦtop, mul_one, hc j]; ring
    · intro k _ hk'
      rw [Finset.mem_range, not_lt] at hk'
      rw [hΦlow k _ (hNmono hk'), mul_zero]
  have hσ2 : ∀ t, (σ ^ (2 * t)) w = w := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, pow_succ', pow_succ', RingHom.mul_def, RingHom.mul_def,
        RingHom.comp_apply, RingHom.comp_apply, ih, hσw]
  have hwint : ‖w‖ ≤ 1 := by rw [← (mulBy_low_coeff K f e hf.1 w).2]; exact hw 1
  have key : ∀ n, (∀ m < n, ‖coeff m G‖ ≤ ‖(l : K)‖) ∧ (∀ k, N k < n → ‖c k‖ ≤ 1) := by
    intro n
    induction n with
    | zero => exact ⟨fun m hm => absurd hm (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨ihG, ihc⟩ := ih
      have hd1 : ∀ k ∈ Finset.range n, ‖d n k‖ ≤ 1 := by
        intro k _
        rw [hd]
        split_ifs with hk
        · exact ihc k hk
        · simp
      have hA := cob_even_sum K l σ hU f e hf (Finset.range n) (d n) hd1
      have hB := eig_even_sum K l σ hU f e hf w hw hσw (Finset.range n) (d n) hd1
      rw [← hH] at hA hB
      have hlowH : ∀ m < n, ‖coeff m (H n)‖ ≤ ‖(l : K)‖ := fun m hm => by
        rw [hlow n m hm.le fun _ _ => hm]; exact ihG m hm
      have claim : ‖coeff n (H n)‖ ≤ 1 ∧ (‖coeff n (H n)‖ ≤ ‖(l : K)‖ ∨ ∃ t, N t = n) := by
        rcases Nat.lt_or_ge n 2 with hn2 | hn2
        · have h0 : ‖coeff n (H n)‖ ≤ ‖(l : K)‖ := by
            rw [hHc, Finset.sum_eq_zero fun k _ => by
              rw [hΦlow k n (by have := hNgt k; omega), mul_zero], sub_zero]
            interval_cases n
            · simp [hf0]
            · simp [hf1]
          exact ⟨h0.trans hl1.le, Or.inl h0⟩
        · rcases GlobalTheory.T.lazard_binomial_norm_ultrametric K l hlp hl1 _ n hn2 (cob_degree K l f e hf (H n) hA n hlowH) with
            h1 | ⟨h1, i, hi0, hni⟩
          · exact ⟨h1.trans hl1.le, Or.inl h1⟩
          · refine ⟨h1, ?_⟩
            rcases Nat.even_or_odd' i with ⟨t, ht | ht⟩
            · right
              refine ⟨t - 1, ?_⟩
              rw [hN, hni]; congr 1; omega
            · left
              have hcong := pow_cong_frob K l σ hU w hwint i
              rw [← hni, ht, pow_succ' σ, RingHom.mul_def, RingHom.comp_apply, hσ2] at hcong
              have hnorm : ‖w ^ n - w‖ = 1 := by
                rw [show w ^ n - w = (w ^ n - σ w) + (σ w - w) by ring,
                  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hw1]; exact hcong.ne), hw1]
                exact max_eq_right hcong.le
              have := eig_degree K l f e hf w hw (H n) hB n hlowH
              rwa [norm_mul, hnorm, mul_one] at this
      refine ⟨fun m hm => ?_, fun k hk => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
        · exact ihG m hm
        · rw [hm]
          by_cases hex : ∃ t, N t = n
          · obtain ⟨t, ht⟩ := hex
            rw [← ht, htopG t, norm_zero]; exact norm_nonneg _
          · rw [← hlow n n le_rfl fun k hk => absurd ⟨k, hk⟩ hex]
            exact claim.2.resolve_right hex
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact ihc k hk
        · rw [htopH k, hk]; exact claim.1
  refine ⟨c, fun j => (key (N j + 1)).2 j (Nat.lt_succ_self _), fun n => ?_⟩
  rw [← hG]
  exact (key (n + 1)).1 n (Nat.lt_succ_self n)
end GlobalTheory.Honda
