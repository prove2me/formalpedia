-- Prove2me | solution 1 for PI.SzCt.UnitaryGroupMassFormula.blocks_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:49.78594+00:00
-- url     : https://prove2.me/submissions/e316fde9-ad77-4169-86ff-701f14e67c8e

import Definitions.hex_34.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_Development
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Definitions.hex_b9.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_FirstCoordinateLeThreeScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
namespace PI.SzCt.UnitaryGroupMassFormula
open PI.SzCt.W
private lemma wSz_eq_wj' (D : D7) (j : ℕ) (τ : D.what₂.Tau) (hj1 : 1 ≤ j) (hj2 : j ≤ D.R.m) :
    DV.wSz D j τ = wj D j τ := by
  unfold DV.wSz wj
  rw [dif_pos ⟨hj1, hj2⟩, dif_pos (by omega : j - 1 < D.R.m)]
private lemma exists_wj_mem_Icc_add_etaSz (D : D7) (L : SizeData₂ D) (τ : D.what₂.Tau) :
    ∃ lo : ℝ, ∀ j, 1 ≤ j → j ≤ D.R.m → lo ≤ wj D j τ ∧ wj D j τ ≤ lo + L.etaSz + 1 := by
  have hPsi : (D.eTau τ : D.R.GG) ∈ D.R.Psi := (D.eTau τ).2
  by_cases htop : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces
  · unfold Formalism.BasicNotions.Host.topPlaces at htop
    rw [Finset.mem_image] at htop
    obtain ⟨t, ht, hteq⟩ := htop
    refine ⟨(L.bT ⟨t, ht⟩ : ℝ) + L.sc.b' / L.sc.x, fun j hj1 hj2 => ?_⟩
    have hw := L.win_top j hj1 hj2 τ ⟨t, ht⟩ hteq.symm
    constructor <;> linarith [hw.1, hw.2]
  · by_cases hthick : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
    · refine ⟨L.sc.b, fun j hj1 hj2 => ?_⟩
      have hw := L.win_thick j hj1 hj2 τ hthick
      constructor <;> linarith [hw.1, hw.2]
    · have hthin : D.host.IsThin (D.eTau τ : D.R.GG) := ⟨hPsi, htop, hthick⟩
      refine ⟨L.sc.w'' D.R.n, fun j hj1 hj2 => ?_⟩
      have hw := L.win_thin j hj1 hj2 τ hthin
      constructor <;> linarith [hw.1, hw.2]
private lemma hcW_e_cast_eq_wj_succ (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (q : ℕ) (hq : q < D.R.m) :
    (((D.hcW u τ).e ⟨q, hq⟩ : ℚ) : ℝ) = wj D (q + 1) τ := by
  unfold wj
  rw [dif_pos (by omega : q + 1 - 1 < D.R.m), D.hcW_e u τ]
  have e : (⟨q + 1 - 1, by omega⟩ : Fin D.R.m) = ⟨q, hq⟩ := Fin.ext (show q + 1 - 1 = q by omega)
  rw [e]
end PI.SzCt.UnitaryGroupMassFormula
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.UnitaryGroupMassFormula
open PI.SzCt.W
namespace PI.SzCt.UnitaryGroupMassFormula
theorem _root_.solution (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau)
    (hj : 1 ≤ j) (hm : j ≤ D.R.m) :
    ∑ i ∈ Finset.Ico D.R.k (D.R.N (j - 1)), DV.nuRow D u j τ i ≤
      2 * (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) * L.etaSz := by
  obtain ⟨lo, hlo⟩ := exists_wj_mem_Icc_add_etaSz D L τ
  have hη : 0 ≤ L.etaSz := L.etaSz_pos.le
  have ht0 : (0 : ℝ) ≤ (D.R.t : ℝ) := Nat.cast_nonneg _
  have hN1 : D.R.N (j - 1) = D.R.k + (j - 1) * (D.R.t + 1) := rfl
  have hterm : ∀ i ∈ Finset.Ico D.R.k (D.R.N (j - 1)), DV.nuRow D u j τ i ≤ L.etaSz := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    obtain ⟨hi1, hi2⟩ := hi
    have ht1 : 0 < D.R.t + 1 := Nat.succ_pos _
    have hlt : i - D.R.k < (j - 1) * (D.R.t + 1) := by rw [hN1] at hi2; omega
    have hq_lt : (i - D.R.k) / (D.R.t + 1) < j - 1 := (Nat.div_lt_iff_lt_mul ht1).2 hlt
    have hqm : (i - D.R.k) / (D.R.t + 1) < D.R.m := lt_of_lt_of_le hq_lt (by omega)
    have hdm := Nat.div_add_mod (i - D.R.k) (D.R.t + 1)
    have hnk : ¬ i < D.R.k := by omega
    have he := hcW_e_cast_eq_wj_succ D u τ _ hqm
    have hnat : ∀ q : ℕ, q < j - 1 → q + 1 ≤ D.R.m ∧ q + 2 ≤ j := fun q h1 => by omega
    obtain ⟨hq1, hq2⟩ := hnat _ hq_lt
    obtain ⟨hlo0, -⟩ := hlo ((i - D.R.k) / (D.R.t + 1) + 1) (Nat.succ_pos _) hq1
    obtain ⟨-, hhi⟩ := hlo j hj hm
    have hw := wSz_eq_wj' D j τ hj hm
    have hiR : (i : ℝ) = (D.R.k : ℝ) + ((D.R.t : ℝ) + 1) * (((i - D.R.k) / (D.R.t + 1) : ℕ) : ℝ) +
        (((i - D.R.k) % (D.R.t + 1) : ℕ) : ℝ) := by
      have hsplit : ∀ A : ℕ, A = i - D.R.k → i = D.R.k + A := fun A hA => by omega
      have h' := hsplit _ hdm
      conv_lhs => rw [h']
      push_cast
      ring
    have hN1R : (D.R.N (j - 1) : ℝ) = (D.R.k : ℝ) + ((j : ℝ) - 1) * ((D.R.t : ℝ) + 1) := by
      rw [hN1]
      push_cast [Nat.cast_sub hj]
      ring
    have hN2R : (D.R.N j : ℝ) = (D.R.k : ℝ) + (j : ℝ) * ((D.R.t : ℝ) + 1) := by
      show ((D.R.k + j * (D.R.t + 1) : ℕ) : ℝ) = _
      push_cast
      ring
    have hqj : ((((i - D.R.k) / (D.R.t + 1) : ℕ) : ℝ)) + 2 ≤ (j : ℝ) := by
      exact_mod_cast hq2
    have hprod : 0 ≤ ((D.R.t : ℝ) + 1) * ((j : ℝ) - (((i - D.R.k) / (D.R.t + 1) : ℕ) : ℝ) - 2) :=
      mul_nonneg (by linarith) (by linarith)
    unfold DV.nuRow DV.srcPar
    rw [dif_neg hnk, dif_pos hqm, hw, hN1R, hN2R, hiR]
    push_cast
    nlinarith
  calc ∑ i ∈ Finset.Ico D.R.k (D.R.N (j - 1)), DV.nuRow D u j τ i
      ≤ ∑ _i ∈ Finset.Ico D.R.k (D.R.N (j - 1)), L.etaSz := Finset.sum_le_sum hterm
    _ = ((D.R.N (j - 1) - D.R.k : ℕ) : ℝ) * L.etaSz := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ 2 * (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) * L.etaSz := by
        have hN : D.R.N (j - 1) - D.R.k = (j - 1) * (D.R.t + 1) := by
          rw [hN1]
          exact Nat.add_sub_cancel_left _ _
        rw [hN, Nat.cast_mul, Nat.cast_sub hj]
        push_cast
        have hjm : (j : ℝ) ≤ (D.R.m : ℝ) := by exact_mod_cast hm
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hp : 0 ≤ (2 * (D.R.m : ℝ) - ((j : ℝ) - 1)) * ((D.R.t : ℝ) + 1) * L.etaSz :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hη
        nlinarith
end PI.SzCt.UnitaryGroupMassFormula
