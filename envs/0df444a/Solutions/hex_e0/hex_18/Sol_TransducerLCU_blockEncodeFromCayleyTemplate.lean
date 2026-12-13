-- Prove2me | solution 1 for TransducerLCU.blockEncodeFromCayleyTemplate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T14:29:31.514591+00:00
-- url     : https://prove2.me/submissions/d6c9049b-3d52-4997-95b8-a4b7a32b60f7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer
import Theorems.hex_b6.hex_44.Thm_TransducerLCU_cayleyPolynomialTwoQueryTemplate
import Theorems.hex_32.hex_3c.Thm_TransducerLCU_substituteTwoQuerySandwich
import Theorems.hex_8a.hex_51.Thm_TransducerLCU_lemma_A_2
import Theorems.hex_a6.hex_f1.Thm_TransducerLCU_theorem_3_5
import Theorems.hex_7d.hex_6d.Thm_TransducerLCU_cayleySignalPolynomialError

open Matrix TransducerLCU Polynomial
open scoped Matrix.Norms.L2Operator

private theorem extractNormOneLe {A : Type} [Fintype A] [DecidableEq A] :
    ‖(1 : Matrix A A ℂ)‖ ≤ 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, one_mul] at hh
  nlinarith [sq_nonneg (‖(1 : Matrix A A ℂ)‖ - 1)]

private theorem extractBlockNorm {Anc Sys : Type} [Fintype Anc] [DecidableEq Anc]
    [Fintype Sys] [DecidableEq Sys] (U : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a0 : Anc) :
    ‖blockOf U a0‖ ≤ ‖U‖ := by
  let J : Matrix (Anc × Sys) Sys ℂ := fun i j => if i = (a0, j) then 1 else 0
  have hJT (i : Sys) (k : Anc × Sys) :
      Jᴴ i k = if k = (a0, i) then 1 else 0 := by
    rw [Matrix.conjTranspose_apply]
    change star (if k = (a0, i) then (1 : ℂ) else 0) = _
    split_ifs <;> simp
  have hGram : Jᴴ * J = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hJT]
    simp [J, mul_ite, Matrix.one_apply, Finset.sum_ite_eq', eq_comm]
  have hCompress : Jᴴ * U * J = blockOf U a0 := by
    ext i j
    have hleft (k : Anc × Sys) : (Jᴴ * U) i k = U (a0, i) k := by
      rw [Matrix.mul_apply]
      simp_rw [hJT, ite_mul, one_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Matrix.mul_apply]
    simp only [hleft, J, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, blockOf]
  have hJ : ‖J‖ ≤ 1 := by
    have h := calc
      ‖J‖ * ‖J‖ = ‖Jᴴ * J‖ := (Matrix.l2_opNorm_conjTranspose_mul_self J).symm
      _ = ‖(1 : Matrix Sys Sys ℂ)‖ := by rw [hGram]
      _ ≤ 1 := extractNormOneLe
    nlinarith [sq_nonneg (‖J‖ - 1)]
  rw [← hCompress]
  calc
    ‖Jᴴ * U * J‖ ≤ ‖Jᴴ * U‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Jᴴ‖ * ‖U‖) * ‖J‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg J)
    _ ≤ (1 * ‖U‖) * 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hJ (norm_nonneg _)) hJ
        (norm_nonneg _) (by positivity)
    _ = _ := by simp

set_option maxHeartbeats 850000 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Sys O : Type) [Fintype Sys] [DecidableEq Sys] [Fintype O] [DecidableEq O]
        (n m : ℕ) (e : Sys ⊕ Fin n ≃ O × Fin m) (ctrl : Fin m → Bool)
        (W₀ W₁ : Matrix (Sys ⊕ Fin n) (Sys ⊕ Fin n) ℂ),
        W₀ ∈ Matrix.unitaryGroup _ ℂ → W₁ ∈ Matrix.unitaryGroup _ ℂ →
        ∀ (K w ρ ε : ℝ), 1 ≤ K → 0 ≤ w → 0 < ρ → ρ ≤ 1 / 4 → 0 < ε →
        ∃ circ : OracleCircuit Unit (fun _ => O) Sys,
          (circ.queryCount : ℝ) ≤ C * (K * ell (1 / ε) + (1 + w) / ρ * ell (1 / ε) ^ 2) ∧
          ∀ (Q : Matrix O O ℂ) (Y : Matrix Sys Sys ℂ) (Γ : Matrix (Fin n) Sys ℂ),
            Q ∈ Matrix.unitaryGroup O ℂ → Yᴴ = Y → ‖Y‖ ≤ ρ →
            let S := W₁ * callOp e false ctrl Q * W₀
            IsTransducer S (cayley Y) Γ → IsUnit (1 - tBlock S) →
            resolventNorm S ≤ K → wComplexity Γ ≤ w →
            ∃ A' : Matrix Sys Sys ℂ, circ.IsBlockEncodingAt (fun _ => Q) 1 0 A' ∧
              ‖A' - ((16 * ρ)⁻¹ : ℂ) • Y‖ ≤ C * ε := by
  obtain ⟨Cpoly, hCpoly, poly⟩ := lemma_A_2
  obtain ⟨Ctemplate, hCtemplate, template⟩ := cayleyPolynomialTwoQueryTemplate
  obtain ⟨Creuse, hCreuse, reuse⟩ := theorem_3_5
  let C : ℝ := 2 * Creuse * (1 + Ctemplate * (1 + 2 * Cpoly)) + (Creuse + 1)
  have hConst : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hConst, ?_⟩
  intro Sys O _ _ _ _ n m e ctrl W₀ W₁ hW₀ hW₁ K w ρ ε hK hw hρ hρ₄ hε
  let δ : ℝ := min ε (1 / 3)
  let L : ℝ := ell (1 / ε)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδhalf : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hL : 1 ≤ L := le_max_left _ _
  have hlog : Real.log (1 / δ) ≤ 2 * L := by
    by_cases h : ε ≤ 1 / 3
    · change Real.log (1 / min ε (1 / 3)) ≤ 2 * L
      rw [min_eq_left h]
      have hh : Real.log (1 / ε) ≤ L := le_max_right _ _
      linarith
    · change Real.log (1 / min ε (1 / 3)) ≤ 2 * L
      rw [min_eq_right (le_of_not_ge h)]
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      norm_num
      linarith
  obtain ⟨p, hpOdd, hpBound, hpError, hpDegree⟩ := poly ρ δ hρ hρ₄ hδ hδhalf
  obtain ⟨k, t, m', e₀, e₁, a₀, a₁, G₀, G₁, G₂, hG₀, hG₁, hG₂, hRealize⟩ :=
    template Sys O n m e ctrl W₀ W₁ hW₀ hW₁ K w hK hw p hpOdd hpBound
  let X := Fin (k + 1) × Sys
  let K' := K + Ctemplate * (max 1 p.natDegree : ℕ) * (1 + w)
  have hK' : 1 ≤ K' := by
    apply hK.trans
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨reuseCirc, hReuseCount, hReuseCorrect⟩ :=
    reuse X (Fin t) K' ε (lt_of_lt_of_le zero_lt_one hK') hε
  obtain ⟨circ, hSubCount, hSubCorrect⟩ :=
    substituteTwoQuerySandwich Sys O k t m' e₀ e₁ a₀ a₁ G₀ G₁ G₂ hG₀ hG₁ hG₂ reuseCirc
  have hDegree : (p.natDegree : ℝ) ≤ (2 * Cpoly) / ρ * L := by
    calc
      _ ≤ (Cpoly / ρ) * Real.log (1 / δ) := hpDegree
      _ ≤ (Cpoly / ρ) * (2 * L) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hOneDegree : (1 : ℝ) ≤ L / ρ := by
    apply (le_div_iff₀ hρ).2
    linarith
  have hMaxDegree : ((max 1 p.natDegree : ℕ) : ℝ) ≤ (1 + 2 * Cpoly) / ρ * L := by
    rw [Nat.cast_max, Nat.cast_one, add_div, add_mul, one_div, mul_comm ρ⁻¹ L,
      ← div_eq_mul_inv]
    apply max_le
    · exact hOneDegree.trans (le_add_of_nonneg_right (by positivity))
    · exact hDegree.trans (le_add_of_nonneg_left (by positivity))
  let B : ℝ := (1 + w) / ρ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hκ : K' ≤ K + Ctemplate * (1 + 2 * Cpoly) * B * L := by
    unfold K'
    apply add_le_add_right
    calc
      _ ≤ Ctemplate * ((1 + 2 * Cpoly) / ρ * L) * (1 + w) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMaxDegree hCtemplate.le) (by positivity)
      _ = _ := by dsimp [B]; ring
  have hCount : (circ.queryCount : ℝ) ≤ C * (K * L + B * L ^ 2) := by
    have hsc : (circ.queryCount : ℝ) ≤ 2 * (reuseCirc.queryCount : ℝ) := by exact_mod_cast hSubCount
    have hr : (reuseCirc.queryCount : ℝ) ≤ Creuse * K' * L := by
      simpa only [max_eq_right hK', mul_assoc] using hReuseCount
    calc
      _ ≤ 2 * (Creuse * K' * L) := hsc.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
      _ ≤ 2 * (Creuse * (K + Ctemplate * (1 + 2 * Cpoly) * B * L) * L) := by
        gcongr
      _ = (2 * Creuse) * (K * L) + (2 * Creuse * Ctemplate * (1 + 2 * Cpoly)) * (B * L ^ 2) := by ring
      _ ≤ C * (K * L) + C * (B * L ^ 2) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [C]
          nlinarith [mul_nonneg hCreuse.le (mul_nonneg hCtemplate.le
            (show 0 ≤ 1 + 2 * Cpoly by positivity))]
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [C]
          nlinarith
      _ = _ := by ring
  refine ⟨circ, hCount, ?_⟩
  intro Q Y Γ hQ hY hNorm
  dsimp only
  intro hS hSInv hSK hSw
  obtain ⟨V, Δ, hT, hTInv, hTK, hV⟩ := hRealize Q Y Γ hQ hY hS hSInv hSK hSw
  obtain ⟨V', hV', herr⟩ :=
    hReuseCorrect (G₂ * callOp e₁ true a₁ Q * G₁ * callOp e₀ false a₀ Q * G₀)
      V Δ hT hTInv hTK
  have hSpec := cayleySignalPolynomialError Y hY p ρ δ hρ hδ.le hNorm hpError
  have hSpec' : ‖blockOf V 0 - ((16 * ρ)⁻¹ : ℂ) • Y‖ ≤ δ := by
    rw [hV]
    simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using hSpec
  refine ⟨blockOf V' 0, hSubCorrect Q V' hQ hV', ?_⟩
  have hComp : ‖blockOf V' 0 - blockOf V 0‖ ≤ Creuse * ε := by
    change ‖blockOf (V' - V) 0‖ ≤ _
    exact (extractBlockNorm _ _).trans herr
  calc
    _ ≤ ‖blockOf V' 0 - blockOf V 0‖ + ‖blockOf V 0 - ((16 * ρ)⁻¹ : ℂ) • Y‖ := by
      rw [← sub_add_sub_cancel (blockOf V' 0) (blockOf V 0)]
      exact norm_add_le _ _
    _ ≤ Creuse * ε + δ := add_le_add hComp hSpec'
    _ ≤ _ := by
      have hc : Creuse + 1 ≤ C := by
        dsimp [C]
        exact le_add_of_nonneg_left (by positivity)
      calc
        _ ≤ Creuse * ε + ε := add_le_add_right hδε _
        _ = (Creuse + 1) * ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hε.le
