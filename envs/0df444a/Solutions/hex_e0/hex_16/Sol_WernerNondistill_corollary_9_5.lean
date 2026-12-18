-- Prove2me | solution 1 for WernerNondistill.corollary_9_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:09:26.955741+00:00
-- url     : https://prove2.me/submissions/2c5c9b4d-a965-4df1-87de-faa44249aba9

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill
import Theorems.hex_75.hex_f1.Thm_WernerNondistill_corollary_9_3
import Theorems.hex_e3.hex_f9.Thm_WernerNondistill_gamma_well_defined

open Matrix
open scoped ComplexOrder
open WernerTwoCopy

namespace C72aux

open WernerTwoCopy

variable {d : ℕ}

/-- The indicator of the diagonal `{(a, a)}`. -/
def Phi (p : Fin d × Fin d) : ℂ := if p.1 = p.2 then 1 else 0

lemma ptw_apply (α : ℝ) (p q : Fin d × Fin d) :
    partialTransposeB (werner d α) p q = ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ *
      ((if p = q then 1 else 0) + (α : ℂ) * (Phi p * Phi q)) := by
  simp only [partialTransposeB, werner, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    WernerTwoCopy.flip, smul_eq_mul, Phi]
  congr 2
  · apply if_congr _ rfl rfl
    constructor
    · intro h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.symm
    · intro h; rw [h]
  · rw [ite_zero_mul_ite_zero, one_mul]
    congr 1
    exact if_congr (and_congr Iff.rfl eq_comm) rfl rfl

lemma diag_sum (f : Fin d × Fin d → ℂ) : ∑ p, Phi p * f p = ∑ a, f (a, a) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Phi, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

lemma npt_form (α : ℝ) :
    star (fun p => Phi p) ⬝ᵥ (partialTransposeB (werner d α) *ᵥ fun p => Phi p) =
      ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ * ((1 + (α : ℂ) * d) * d) := by
  have hPP : ∀ p : Fin d × Fin d, Phi p * Phi p = Phi p := by
    intro p; unfold Phi; split_ifs <;> simp
  have hsP : ∑ p : Fin d × Fin d, Phi p = d := by
    have := diag_sum (d := d) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; simp
  have hstar : ∀ p : Fin d × Fin d, star (Phi p) = Phi p := by
    intro p; unfold Phi; split_ifs <;> simp
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hstar, ptw_apply]
  have hin : ∀ p : Fin d × Fin d, ∑ q, ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ *
      ((if p = q then 1 else 0) + (α : ℂ) * (Phi p * Phi q)) * Phi q =
      ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ * (Phi p * (1 + (α : ℂ) * d)) := by
    intro p
    have e : ∀ q, ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ *
        ((if p = q then 1 else 0) + (α : ℂ) * (Phi p * Phi q)) * Phi q =
        ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ * ((if p = q then 1 else 0) * Phi q +
          (α : ℂ) * Phi p * (Phi q * Phi q)) := by
      intro q; ring
    simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, hPP, hsP]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp only [hin]
  have e2 : ∀ p : Fin d × Fin d, Phi p * (((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ * (Phi p * (1 + (α : ℂ) * d))) =
      ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ * (1 + (α : ℂ) * d) * Phi p := by
    intro p; rw [← mul_assoc, mul_comm (Phi p), mul_assoc, ← mul_assoc (Phi p), hPP]; ring
  simp only [e2, ← Finset.mul_sum, hsP]
  ring

end C72aux

open WernerNondistill C72aux in
/-- **Corollary 9.5.** -/
theorem solution (k : ℕ) (hk : 2 ≤ k) (d : ℕ) (hd : 1 / gamma k < d) :
    -gamma k < -1 / (d : ℝ) ∧
      ∀ α : ℝ, -gamma k ≤ α → α < -1 / (d : ℝ) →
        ¬ (partialTransposeB (werner d α)).PosSemidef ∧ ¬ NCopyDistillable (werner d α) k := by
  obtain ⟨-, ⟨hg0, hg1⟩, -⟩ := gamma_well_defined k hk
  have hinv : (2 : ℝ) ≤ 1 / gamma k := by
    rw [le_div_iff₀ hg0]; linarith
  have hdr : (2 : ℝ) < d := lt_of_le_of_lt hinv hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ d := hdr.le
    exact_mod_cast this
  have hgd : 1 < gamma k * d := by
    have := (div_lt_iff₀ hg0).mp hd
    linarith
  have hlt : -gamma k < -1 / (d : ℝ) := by
    have : 1 / (d : ℝ) < gamma k := by
      rw [div_lt_iff₀ hdpos]; linarith
    rw [neg_div]; linarith
  refine ⟨hlt, fun α hα1 hα2 => ⟨?_, ?_⟩⟩
  · intro hpsd
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun p => Phi p)
    rw [npt_form] at h0
    have hc : ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ * ((1 + (α : ℂ) * d) * d) =
        ((((d : ℝ) ^ 2 + α * d)⁻¹ * ((1 + α * d) * d) : ℝ) : ℂ) := by push_cast; ring
    rw [hc] at h0
    have h1 := Complex.zero_le_real.mp h0
    have hpos : 0 < ((d : ℝ) ^ 2 + α * d)⁻¹ := inv_pos.mpr (by nlinarith)
    have hneg : 1 + α * d < 0 := by
      have := (lt_div_iff₀ hdpos).mp (show α < -1 / (d : ℝ) from hα2)
      linarith
    have : ((d : ℝ) ^ 2 + α * d)⁻¹ * ((1 + α * d) * d) < 0 :=
      mul_neg_of_pos_of_neg hpos (mul_neg_of_neg_of_pos hneg hdpos)
    linarith
  · have hαneg : α < 0 := by
      have : -1 / (d : ℝ) < 0 := by apply div_neg_of_neg_of_pos <;> linarith
      linarith
    exact (corollary_9_3 d hd2 k hk α (by linarith) (by linarith)).1 hα1
