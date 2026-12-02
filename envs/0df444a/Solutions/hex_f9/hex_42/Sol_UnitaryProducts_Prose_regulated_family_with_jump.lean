-- Prove2me | solution 1 for UnitaryProducts.Prose.regulated_family_with_jump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:13.46363+00:00
-- url     : https://prove2.me/submissions/7899b211-e394-426b-92ab-185e85040b79

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution [NeZero d] :
    ∃ H : ℝ → 𝕄, IsRegulated H 0 1 ∧
      (∀ t, (H t).IsHermitian) ∧
      Tendsto H (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) ∧
      Tendsto H (𝓝[>] (1 / 2 : ℝ)) (𝓝 1) ∧ (0 : 𝕄) ≠ 1 := by
  let H : ℝ → 𝕄 := fun t ↦ if t < 1 / 2 then 0 else 1
  have hpieces : ∀ (j : ℕ), j < 2 → ∀ x ∈ Ioo ((j : ℝ) / 2) (((j + 1 : ℕ) : ℝ) / 2),
      H x = (if j = 0 then 0 else 1) := by
    intro j hj x hx
    have hjcases : j = 0 ∨ j = 1 := by omega
    rcases hjcases with rfl | rfl
    · have hx' : x < 1 / 2 := by simpa using hx.2
      simp only [H, if_pos hx']
      rfl
    · have hx' : ¬ x < 1 / 2 := by have := hx.1; norm_num at this; linarith
      simp only [H, if_neg hx', if_neg Nat.one_ne_zero]
  have hr : IsRegulated H 0 1 := by
    simpa only [Nat.cast_zero, zero_div, Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0)]
      using piecewise_regulated H (fun j ↦ (j : ℝ) / 2)
        (fun j ↦ if j = 0 then 0 else 1) 2 hpieces
  refine ⟨H, hr, ?_, ?_, ?_, zero_ne_one⟩
  · intro t
    dsimp [H]
    split <;> simp
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [H, mem_Iio] at ht ⊢
    rw [if_pos ht]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [H, mem_Ioi] at ht ⊢
    rw [if_neg (not_lt.mpr ht.le)]
end UnitaryProducts.Prose
