-- Prove2me | solution 1 for WernerNondistill.corollary_7_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:57:26.032487+00:00
-- url     : https://prove2.me/submissions/1884c780-2af9-42a7-adff-28eda4f9efed

import Mathlib
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Theorems.hex_75.hex_aa.Thm_WernerNondistill_theorem_7_1

open Matrix
open scoped ComplexOrder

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

open WernerTwoCopy C72aux in
/-- **Corollary 7.2.** -/
theorem solution (d : ℕ) (hd : 3 ≤ d) (α : ℝ) (hα1 : -1 / 2 ≤ α) (hα2 : α < -1 / (d : ℝ)) :
    ¬ (partialTransposeB (werner d α)).PosSemidef ∧ ¬ TwoCopyDistillable (werner d α) ∧
      ¬ OneCopyDistillable (werner d α) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hαneg : α < 0 := by
    have : -1 / (d : ℝ) < 0 := by apply div_neg_of_neg_of_pos <;> linarith
    linarith
  have h71 := WernerNondistill.theorem_7_1 d (by omega) α (by linarith) (by linarith)
  have hT : ¬ TwoCopyDistillable (werner d α) := h71.1.mpr hα1
  refine ⟨?_, hT, fun h => hT (h71.2.mpr h)⟩
  intro hpsd
  have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun p => Phi p)
  rw [npt_form] at h0
  -- the value is the real number `(d² + α d)⁻¹ (1 + α d) d < 0`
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
