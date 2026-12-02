-- Prove2me | solution 1 for UnitaryProducts.PaperProof.exists_rounded_evolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:54:08.510159+00:00
-- url     : https://prove2.me/submissions/e4d53bf7-3b7c-47e0-aec5-1c98de85721e

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Theorems.hex_a5.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_sample_mem
public import Theorems.hex_97.hex_61.Thm_UnitaryProducts_Paper_exists_unique_evolution
public import Theorems.hex_85.hex_0d.Thm_UnitaryProducts_Paper_regulated_evolution_rounded
public import Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale
public import Theorems.hex_27.hex_06.Thm_UnitaryProducts_Paper_regulated_unscale
public import Theorems.hex_61.hex_b3.Thm_UnitaryProducts_Paper_rounded_hamiltonian_regulated
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (K : ℝ → 𝕄) (hK : IsTimeDepHamiltonian K) :
    ∃ V, IsEvolution (fun t ↦ K (sample N (t / T))) V 0 T ∧
      V T = evol (K 1) (T / (2 * N)) *
        (unitProduct (fun s ↦ (T / N) • K s) N).1 * evol (K 0) (-(T / (2 * N))) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : IsRegulated (fun s ↦ K (sample N s)) 0 1 := by
    simpa only [sample, clock, mul_comm] using
      regulated_unscale hn (rounded_hamiltonian_regulated K N)
  obtain ⟨V, hV, -⟩ := exists_unique_evolution
    (fun t ↦ K (sample N (t / T))) T hT
    (fun t ht ↦ hK _ (sample_mem (N := N)
      ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩))
    (regulated_rescale hT hr)
  refine ⟨V, hV, regulated_evolution_rounded.2 K hK T N hT hN V ?_⟩
  simpa only [sample, clock, mul_div_assoc] using hV
end UnitaryProducts.PaperProof
