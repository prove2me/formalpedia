-- Prove2me | solution 1 for GlobalTheory.Mem.An.jacobi_mean_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:32.458327+00:00
-- url     : https://prove2.me/submissions/0e20819a-b541-454e-be5a-6dc84bf9c734

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
import Theorems.hex_95.hex_3c.Thm_GlobalTheory_Mem_An_JacobiMean_abs_jacobi_le
import Theorems.hex_24.hex_e2.Thm_GlobalTheory_Mem_An_JacobiMean_exc_unique
import Theorems.hex_9e.hex_25.Thm_GlobalTheory_Mem_An_JacobiMean_twisted_sum_le
import Theorems.hex_f5.hex_98.Thm_GlobalTheory_Mem_An_JacobiMean_mean_PP_le
import Theorems.hex_c4.hex_a4.Thm_GlobalTheory_Mem_An_JacobiMean_eventually_sizes
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_22.hex_36.Thm_GlobalTheory_Mem_An_card_primes_residue_ge_rpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
open JacobiMean
namespace GlobalTheory.Mem.An
theorem _root_.solution :
    GlobalTheory.Mem.An.TZRat → GlobalTheory.Mem.An.PageThm → Formalism.ZeroFreeDirichlet.ZFRDirichlet → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ x : ℝ, x₀ ≤ x → ∀ m₀ a₀ : ℕ, 8 ∣ m₀ → 0 < m₀ → Nat.Coprime a₀ m₀ → ∀ X : ℝ, 0 < X → (1 / 4) * Real.log x ^ 2 * Real.log m₀ ≤ Real.log X → x ^ (eps / 6) ≤ Real.log X → ∃ nStar : ℕ, ∀ s : ℕ, 1 < s → Squarefree s → Nat.Coprime s m₀ → (s : ℝ) ≤ x ^ (800 : ℝ) → s ≠ nStar → |(∑ p ∈ Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X, (jacobiSym (p : ℤ) s : ℝ)) / (Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X).card| ≤ C' * Real.exp (-c' * Real.log x ^ 2) := by
  intro hTZ hPage _ eps h0 h1
  classical
  obtain ⟨x₁, hcount⟩ := card_primes_residue_ge_rpow hTZ eps h0 h1
  obtain ⟨c₂, c₃, CA, cS, h2, h3, hA, -, H⟩ := hTZ
  obtain ⟨cP, hcP, HP⟩ := hPage
  set c' : ℝ := min 1 (min (c₃ / 8) (cP / 8)) with hc'
  have hc'0 : 0 < c' := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hc'1 : c' ≤ 1 := min_le_left _ _
  have hc'2 : c' ≤ c₃ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hc'3 : c' ≤ cP / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.1 (eventually_sizes (a := eps / 6) (K := 200 + 1 / c₃) (c := c')
    (κ := 1 / (4 * CA + 48)) (B := 8 * c₂) (by positivity) (by positivity) hc'0 (by positivity))
  refine ⟨max x₁ x₂, 4 * CA + 100, c', by positivity, hc'0, ?_⟩
  intro x hx m₀ a₀ h8 hm0 ha X hX0 hH1 hH2
  obtain ⟨k1, k2, k3, k4, k5⟩ := hx₂ x (le_trans (le_max_right _ _) hx)
  have hm8 : 8 ≤ m₀ := Nat.le_of_dvd hm0 h8
  have hm8' : (8 : ℝ) ≤ m₀ := by exact_mod_cast hm8
  have hcard := hcount x (le_trans (le_max_left _ _) hx) m₀ a₀ (by omega) ha X hX0 hH1 hH2
  set l := Real.log x with hl
  set e := Real.exp (-c' * l ^ 2) with he
  have he0 : 0 < e := Real.exp_pos _
  set Z : ℝ := m₀ * x ^ (800 : ℝ) with hZ
  have hx800 : 1 ≤ x ^ (800 : ℝ) := Real.one_le_rpow k1 (by norm_num)
  have hZ8 : 8 ≤ Z := by rw [hZ]; exact le_trans hm8' (le_mul_of_one_le_right (by positivity) hx800)
  have hlZ : Real.log Z = Real.log m₀ + 800 * l := by
    rw [hZ, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith)]
  have hlZ0 : 0 < Real.log Z := Real.log_pos (by linarith)
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ k2
  have hl4 : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ k2 (by norm_num)
  have hl3 : l ^ 3 ≤ l ^ 4 := pow_le_pow_right₀ k2 (by norm_num)
  have hl1 : l ≤ l ^ 2 := le_self_pow₀ k2 (by norm_num)
  have hK : 200 * l ^ 4 + l ^ 4 / c₃ ≤ Real.log X := by
    refine le_trans (le_of_eq ?_) (k4.trans hH2); ring
  have hK0 : 0 ≤ l ^ 4 / c₃ := by positivity
  have hK1 : l ^ 4 ≤ c₃ * Real.log X := by
    have : l ^ 4 / c₃ ≤ Real.log X := by linarith
    rwa [div_le_iff₀' h3] at this
  have hmain : l ^ 2 * Real.log Z ≤ 8 * Real.log X := by
    have : l ^ 2 * (Real.log m₀ + 800 * l) = l ^ 2 * Real.log m₀ + 800 * l ^ 3 := by ring
    rw [hlZ, this]; linarith
  have hX16 : 16 ≤ X := by
    have := Real.log_le_sub_one_of_pos hX0
    linarith
  have hlX0 : 0 < Real.log X := Real.log_pos (by linarith)
  rw [le_div_iff₀ (by positivity)] at k5
  have hcl : c' * l ^ 2 ≤ l ^ 2 := mul_le_of_le_one_left (by positivity) hc'1
  have k6 : 4 * (CA * e) + 48 * e ≤ 1 := by linarith
  have hAe : 0 < CA * e := by positivity

  have hexp : ∀ c L : ℝ, c' ≤ c / 8 → 0 < L → L ≤ Real.log Z → Real.exp (-c * Real.log X / L) ≤ e := by
    intro c L hc hL hLZ
    apply Real.exp_le_exp.2
    rw [div_le_iff₀ hL]
    have a1 : l ^ 2 * L ≤ 8 * Real.log X := le_trans (by gcongr) hmain
    have a2 : c' * (l ^ 2 * L) ≤ c / 8 * (8 * Real.log X) :=
      mul_le_mul hc a1 (by positivity) (by linarith)
    linarith
  set lo := 1 - cP / Real.log Z with hlo
  have hδ : 24 * X ^ (lo - 1) ≤ 24 * e := by
    have := hexp cP (Real.log Z) hc'3 hlZ0 le_rfl
    have e2 : X ^ (lo - 1) = Real.exp (-cP * Real.log X / Real.log Z) := by
      rw [Real.rpow_def_of_pos hX0, hlo]; congr 1; ring
    rw [e2]; linarith
  have h25 : X ^ (-(2 : ℝ) / 5) ≤ e := by
    rw [Real.rpow_def_of_pos hX0]
    apply Real.exp_le_exp.2
    linarith
  have hodd : ∀ s : ℕ, Nat.Coprime s m₀ → Odd s := fun s hs =>
    Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right (Dvd.dvd.trans (by norm_num) h8) hs)
  have hMZ : ∀ s : ℕ, (s : ℝ) ≤ x ^ (800 : ℝ) → ((m₀ * s : ℕ) : ℝ) ≤ Z := fun s hs => by
    rw [hZ, Nat.cast_mul]; gcongr

  have hgood : ∀ s : ℕ, 1 < s → Squarefree s → Nat.Coprime s m₀ → (s : ℝ) ≤ x ^ (800 : ℝ) → ¬ Exc m₀ a₀ lo s →
      |(∑ p ∈ Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X, (jacobiSym (p : ℤ) s : ℝ)) / (Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X).card| ≤
        (4 * CA + 100) * e := by
    intro s hs1 hsq hc hsx hE
    have hM8 : 8 ≤ m₀ * s := le_trans hm8 (Nat.le_mul_of_pos_right _ (by omega))
    haveI : NeZero (m₀ * s) := ⟨by omega⟩
    have hM4 : (m₀ * s) % 4 ≠ 2 := by
      have : 8 ∣ m₀ * s := h8.mul_right s
      omega
    obtain ⟨-, -, HC⟩ := H (m₀ * s) (by omega) hM4
    have hM8' : (8 : ℝ) ≤ ((m₀ * s : ℕ) : ℝ) := by exact_mod_cast hM8
    have hlM0 : 0 < Real.log ((m₀ * s : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hlM : Real.log ((m₀ * s : ℕ) : ℝ) ≤ Real.log Z := Real.log_le_log (by linarith) (hMZ s hsx)
    have hrange : ((m₀ * s : ℕ) : ℝ) ^ c₂ ≤ X := by
      rw [← Real.log_le_log_iff (by positivity) hX0, Real.log_rpow (by linarith)]
      have a1 : 8 * c₂ * Real.log ((m₀ * s : ℕ) : ℝ) ≤ l ^ 2 * Real.log Z :=
        mul_le_mul (by linarith) hlM hlM0.le (by linarith)
      linarith
    have hsq3 : Real.exp (-Real.sqrt (c₃ * Real.log X)) ≤ e := by
      apply Real.exp_le_exp.2
      have : l ^ 2 ≤ Real.sqrt (c₃ * Real.log X) := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have hb := twisted_sum_le (lo := lo) (X := X) (ρ := 2 * (CA * e)) (δ := 24 * e) hm8 ha hs1 (hodd s hc) hsq hc
      (by positivity) (by linarith) (by linarith) hX16 hδ (fun b θ β hb hθ => by
        have hq := HC b θ β hb hθ X hrange
        have hE0 : 0 ≤ Formalism.HermitianLattices.GL2PrimeSums.Emain θ β X :=
          (mul_nonneg_iff_of_pos_left (by positivity)).1 (le_trans (abs_nonneg _) hq)
        refine hq.trans (mul_le_mul_of_nonneg_right ?_ hE0)
        have := mul_le_mul_of_nonneg_left (add_le_add (hexp c₃ _ hc'2 hlM0 hlM) hsq3) hA.le
        linarith) hE
    have := mean_PP_le (fun p => (jacobiSym (p : ℤ) s : ℝ)) (fun p => abs_jacobi_le _ _) (by linarith)
      (by positivity) (by linarith) hcard hb
    linarith
  by_cases hex : ∃ s : ℕ, Squarefree s ∧ Nat.Coprime s m₀ ∧ (s : ℝ) ≤ x ^ (800 : ℝ) ∧ Exc m₀ a₀ lo s
  · obtain ⟨n, n1, n2, n3, n4⟩ := hex
    refine ⟨n, fun s hs1 hsq hc hsx hne => hgood s hs1 hsq hc hsx fun hE => hne ?_⟩
    exact exc_unique (HP Z (by linarith)) (hodd s hc) hsq hc (hMZ s hsx) (hodd n n2) n1 n2 (hMZ n n3) hE n4
  · exact ⟨0, fun s hs1 hsq hc hsx _ => hgood s hs1 hsq hc hsx fun hE => hex ⟨s, hsq, hc, hsx, hE⟩⟩
end GlobalTheory.Mem.An
