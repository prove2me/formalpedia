-- Prove2me | solution 1 for TransducerLCU.theorem_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T13:11:46.125236+00:00
-- url     : https://prove2.me/submissions/efefcd29-6011-4e8a-a57d-12d330d00b3a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer
import Theorems.hex_59.hex_12.Thm_TransducerLCU_cayleySelectSandwich
import Theorems.hex_f5.hex_ae.Thm_TransducerLCU_cayleySplitCatalyst
import Theorems.hex_39.hex_30.Thm_TransducerLCU_cayleySplitPrivateResolvent

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private theorem catalystNormOfGram {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ) (t : ℝ)
    (hY : Yᴴ = Y) (ht : 1 ≤ t)
    (hGram : Γᴴ * Γ = (t : ℂ) • (1 + Y * Y)⁻¹ - 1) :
    wComplexity Γ ≤ t - 1 := by
  let B : Matrix ι ι ℂ := 1 + Y * Y
  have hYY : (Y * Y).PosSemidef := by
    simpa only [hY] using Matrix.posSemidef_conjTranspose_mul_self Y
  have hB : B.PosDef := (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef).add_posSemidef hYY
  have hOneLe : (1 : Matrix ι ι ℂ) ≤ B := by
    apply Matrix.le_iff.mpr
    change (1 + Y * Y - 1).PosSemidef
    rw [add_sub_cancel_left]
    exact hYY
  have hOne : (0 : Matrix ι ι ℂ) ≤ 1 :=
    (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef).nonneg
  have hBU : IsUnit B := hB.isUnit
  have hInvLe : B⁻¹ ≤ 1 := by
    have h := CStarAlgebra.inv_le_inv
      (a := (1 : (Matrix ι ι ℂ)ˣ)) (b := hBU.unit)
      (by simpa only [Units.val_one] using hOne)
      (by simpa only [Units.val_one, hBU.unit_spec] using hOneLe)
    simpa only [Matrix.coe_units_inv, Units.val_one, inv_one, hBU.unit_spec] using h
  have hGap : (1 - B⁻¹).PosSemidef := Matrix.le_iff.mp hInvLe
  have hScaledGap : ((t : ℂ) • (1 - B⁻¹)).PosSemidef := by
    have ht0 : 0 ≤ t := le_trans zero_le_one ht
    exact hGap.smul (a := (t : ℂ)) (by exact_mod_cast ht0)
  rw [wComplexity, pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap (Γᴴ * Γ) (sub_nonneg.mpr ht)
    (Matrix.posSemidef_conjTranspose_mul_self Γ).nonneg).2
  apply Matrix.le_iff.mpr
  rw [hGram, Algebra.algebraMap_eq_smul_one]
  change ((((t - 1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) - ((t : ℂ) • B⁻¹ - 1)).PosSemidef
  have hEqual :
      (((t - 1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) - ((t : ℂ) • B⁻¹ - 1) =
        (t : ℂ) • (1 - B⁻¹) := by
    push_cast
    module
  rw [hEqual]
  exact hScaledGap

set_option maxHeartbeats 750000 in
theorem solution {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (hC : 1 ≤ D.Cmax)
    (q : Ix → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (Up : Matrix Ix Ix ℂ) (hUp : Up ∈ Matrix.unitaryGroup Ix ℂ)
    (hUp0 : ∀ j, Up j i0 = (Real.sqrt (q j) : ℂ)) :
    (∃ W₀ W₁ : Matrix ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys)))
        ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ℂ,
      W₀ ∈ Matrix.unitaryGroup _ ℂ ∧ W₁ ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        cayleyS D i0 sig0 Up P = W₁ * Matrix.fromBlocks 1 0 0 (D.selQ P) * W₀) ∧
    ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Hm : Ix → Matrix Sys Sys ℂ),
      (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
      (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (Hm j)) →
      let Y : Matrix Sys Sys ℂ := ∑ j, (q j : ℂ) • Hm j
      let S := cayleySplit D i0 sig0 Up P
      ∃ Γ, IsTransducer S (cayley Y) Γ ∧
        Γᴴ * Γ = ((2 * (1 + ∑ j, q j * D.C j) : ℝ) : ℂ) • (1 + Y * Y)⁻¹ - 1 ∧
        wComplexity Γ ≤ 1 + 2 * ∑ j, q j * D.C j ∧
        IsUnit (1 - tBlock S) ∧
        resolventNorm S ≤ 6 * D.Cmax := by
  refine ⟨cayleySelectSandwich i0 sig0 D Up hUp, ?_⟩
  intro P Hm hP hHm
  let Y : Matrix Sys Sys ℂ := ∑ j, (q j : ℂ) • Hm j
  let Tmean : ℝ := ∑ j, q j * D.C j
  have hHerm (j : Ix) : (D.U P j)ᴴ = D.U P j := (hHm j).2.1
  have hSignal (j : Ix) : (Hm j)ᴴ = Hm j := by
    rw [← (hHm j).2.2]
    ext x y
    exact congrFun (congrFun (hHerm j) (sig0, x)) (sig0, y)
  have hY : Yᴴ = Y := by
    dsimp only [Y]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.conjTranspose_smul, hSignal j]
  have hMean : 0 ≤ Tmean := Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (by positivity)
  have ht : 1 ≤ 2 * (1 + Tmean) := by linarith
  obtain ⟨Γ, hS, hGram⟩ :=
    cayleySplitCatalyst i0 sig0 D q hq hq1 Up hUp hUp0 P Hm hP hHm
  obtain ⟨hInv, hRes⟩ := cayleySplitPrivateResolvent i0 sig0 D hC Up hUp P hP hHerm
  have hNorm : wComplexity Γ ≤ 1 + 2 * Tmean := by
    calc
      _ ≤ 2 * (1 + Tmean) - 1 :=
        catalystNormOfGram Y Γ (2 * (1 + Tmean)) hY ht hGram
      _ = _ := by ring
  exact ⟨Γ, hS, hGram, hNorm, hInv, hRes⟩
