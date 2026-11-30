-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.col_setup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:33:07.154231+00:00
-- url     : https://prove2.me/submissions/b0c522a4-3d5d-49e3-b9e7-a99e455be09e

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_b4.hex_36.Thm_Formalism_MainNotions_flipTwoThree_lamCol_stepB
import Theorems.hex_f5.hex_53.Thm_Formalism_MainNotions_flipTwoThree_mem_tops
import Theorems.hex_a0.hex_e9.Thm_Formalism_HermitianLattices_TraceIntegrality_column_top_entry
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (Cn x b L b' Sc eta K : ℝ) (hK1 : 1 ≤ K) (hKC : Cn ≤ K)
    (hN : Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta) (hW : Wts D u Cn x b b' Sc eta) :
    ∃ (κ : ℕ) (lam : D.what₂.Tau → Fin (κ + 1 + 1) → ℤ),
      D.R.k = κ + 1 + 1 ∧ (∀ τ, Antitone (lam τ)) ∧
      (∀ τ, colAbs D u τ = (wt (lam τ) : ℝ)) ∧ (∀ τ, colAbsP D u τ = (wt (plus (lam τ)) : ℝ)) ∧
      (∀ τ, firstColumnSpread D u τ = (plus (lam τ) 0 : ℝ)) ∧
      (∀ τ, (lamCol D u τ (D.R.k - 1) : ℝ) = (lam τ (Fin.last (κ + 1)) : ℝ)) ∧
      (∀ τ ∈ tops D, x * b ≤ aT D u τ ∧ aT D u τ ≤ 2 * (x * b) ∧ b' ≤ bT D u τ ∧ bT D u τ ≤ 2 * b') ∧
      (∀ τ ∈ tops D, (wt (lam τ) : ℝ) ≤ aT D u τ + (((κ + 1 : ℕ) : ℝ) + 1) * (K * Sc)) ∧
      (∀ τ ∈ tops D, (wt (plus (lam τ)) : ℝ) ≤ aT D u τ + (((κ + 1 : ℕ) : ℝ) + 1) * (bT D u τ + K * Sc)) ∧
      (∀ τ, τ ∉ tops D → (wt (plus (lam τ)) : ℝ) ≤ (((κ + 1 : ℕ) : ℝ) + 1 + 3) * (K * Sc)) ∧
      (∀ τ, τ ∉ tops D → (wt (lam τ) : ℝ) ≤ (2 * Cn + 4) * (((κ + 1 : ℕ) : ℝ) + 1) * (K * Sc)) ∧
      (∀ τ, τ ∉ tops D → |(lam τ (Fin.last (κ + 1)) : ℝ)| ≤ (2 * Cn + 4) * (K * Sc)) := by
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  have hSc : 1 ≤ Sc := hN.2.2.2.2.2.2.1
  obtain ⟨κ, hκ⟩ : ∃ κ, D.R.k = κ + 1 + 1 := ⟨D.R.k - 2, by have := D.R.m_add_three_le_k; omega⟩
  have hint : ∀ τ (i : Fin (κ + 1 + 1)), ∃ z : ℤ, lamCol D u τ i = z :=
    fun τ i => (hW τ).1 i (by have := i.2; omega)
  choose lam hlam using hint
  have hl : ∀ τ (i : Fin (κ + 1 + 1)), (lamCol D u τ i : ℝ) = (lam τ i : ℝ) := fun τ i => by
    rw [hlam τ i]; norm_cast
  have hk1 : D.R.k - 1 = κ + 1 := by omega
  have hlk : ∀ τ, (lamCol D u τ (D.R.k - 1) : ℝ) = (lam τ (Fin.last (κ + 1)) : ℝ) := fun τ => by
    rw [← hl τ (Fin.last (κ + 1)), hk1, Fin.val_last]
  have hl0 : ∀ τ, (lamCol D u τ 0 : ℝ) = (lam τ 0 : ℝ) := fun τ => by
    rw [← hl τ 0]; rfl
  have hanti : ∀ τ, Antitone (lam τ) := fun τ => by
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    have h1 := lamCol_stepB D u τ i (by have := i.2; omega)
    have h2 := hlam τ i.succ
    have h3 := hlam τ i.castSucc
    rw [Fin.val_succ] at h2
    rw [Fin.val_castSucc] at h3
    rw [h2, h3] at h1
    have h4 : lam τ i.succ < lam τ i.castSucc + 1 := by exact_mod_cast h1
    omega
  have hKSc : Sc ≤ K * Sc := by nlinarith
  have hwt : ∀ τ, colAbs D u τ = (wt (lam τ) : ℝ) := fun τ => by
    unfold colAbs wt
    rw [hκ, Finset.sum_range]
    push_cast
    exact Finset.sum_congr rfl fun i _ => hl τ i
  have hwtp : ∀ τ, colAbsP D u τ = (wt (plus (lam τ)) : ℝ) := fun τ => by
    unfold colAbsP wt plus
    rw [hlk τ, hκ, Finset.sum_range]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [hl τ i]
  have hp1 : ∀ τ, firstColumnSpread D u τ = (plus (lam τ) 0 : ℝ) := fun τ => by
    unfold firstColumnSpread plus
    rw [hlk τ, hl0 τ]; push_cast; ring
  have htop : ∀ τ ∈ tops D, ((wt (lam τ) : ℝ) ≤ aT D u τ + (((κ + 1 : ℕ) : ℝ) + 1) * (K * Sc)) ∧
      ((wt (plus (lam τ)) : ℝ) ≤ aT D u τ + (((κ + 1 : ℕ) : ℝ) + 1) * (bT D u τ + K * Sc)) := by
    intro τ hτ
    obtain ⟨-, -, hb1, -, hmid⟩ := (hW τ).2.1 ((mem_tops D τ).1 hτ)
    rw [hlk τ] at hb1
    have hbt : (0 : ℤ) ≤ -lam τ (Fin.last (κ + 1)) := by
      have : (0 : ℝ) ≤ ((-lam τ (Fin.last (κ + 1)) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hS0 : (0 : ℤ) ≤ ⌊K * Sc⌋ := Int.floor_nonneg.2 (by positivity)
    obtain ⟨c1, c2⟩ := Formalism.HermitianLattices.TraceIntegrality.column_top_entry κ (lam τ) (lam τ 0) (-lam τ (Fin.last (κ + 1))) ⌊K * Sc⌋
      hbt hS0 rfl (by ring) (fun i hi0 hil => by
        have hi1 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
        have hi2 : (i : ℕ) < D.R.k - 1 := by
          rw [hk1]
          have h5 : (i : ℕ) ≠ κ + 1 := fun h => hil (Fin.ext (by rw [h, Fin.val_last]))
          have := i.2
          omega
        obtain ⟨m1, m2⟩ := hmid i hi1 hi2
        rw [hl τ i] at m1 m2
        refine ⟨by exact_mod_cast m1, Int.le_floor.2 (by linarith)⟩)
    have hfl : (⌊K * Sc⌋ : ℝ) ≤ K * Sc := Int.floor_le _
    have c1' : (wt (lam τ) : ℝ) ≤ (lam τ 0 : ℝ) + ((κ : ℝ) + 2) * (⌊K * Sc⌋ : ℝ) := by exact_mod_cast c1
    have c2' : (wt (plus (lam τ)) : ℝ) ≤
        (lam τ 0 : ℝ) + ((κ : ℝ) + 2) * (-(lam τ (Fin.last (κ + 1)) : ℝ) + (⌊K * Sc⌋ : ℝ)) := by
      exact_mod_cast c2
    have hκ0 : (0 : ℝ) ≤ (κ : ℝ) + 2 := by positivity
    unfold aT bT
    rw [hl0 τ, hlk τ]
    push_cast
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hfl hκ0]
    · nlinarith [mul_le_mul_of_nonneg_left hfl hκ0]
  have hnt : ∀ τ, τ ∉ tops D → ∀ i : Fin (κ + 1 + 1), 0 ≤ (lam τ i : ℝ) ∧ (lam τ i : ℝ) ≤ Cn * Sc := by
    intro τ hτ i
    have := (hW τ).2.2.1 (fun h => hτ ((mem_tops D τ).2 h)) i (by have := i.2; omega)
    rwa [hl τ i] at this
  have hCS : Cn * Sc ≤ K * Sc := mul_le_mul_of_nonneg_right hKC (by linarith)
  have hKS0 : 0 ≤ K * Sc := by positivity
  refine ⟨κ, lam, hκ, hanti, hwt, hwtp, hp1, hlk, ?_, fun τ hτ => (htop τ hτ).1, fun τ hτ => (htop τ hτ).2,
    ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨t1, t2, t3, t4, -⟩ := (hW τ).2.1 ((mem_tops D τ).1 hτ)
    exact ⟨t1, t2, t3, t4.le⟩
  · intro τ hτ
    have h1 : (wt (plus (lam τ)) : ℝ) ≤ ∑ _i : Fin (κ + 1 + 1), K * Sc := by
      unfold wt plus
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      have := hnt τ hτ i
      have := hnt τ hτ (Fin.last (κ + 1))
      linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1 ⊢
    nlinarith
  · intro τ hτ
    have h1 : (wt (lam τ) : ℝ) ≤ ∑ _i : Fin (κ + 1 + 1), K * Sc := by
      unfold wt
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      have := hnt τ hτ i
      linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1 ⊢
    have hκ0 : (0 : ℝ) ≤ ((κ : ℝ) + 1 + 1) * (K * Sc) := by positivity
    nlinarith
  · intro τ hτ
    have := hnt τ hτ (Fin.last (κ + 1))
    rw [abs_of_nonneg this.1]
    nlinarith
end Formalism.MainNotions.flipTwoThree
