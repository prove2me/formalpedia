-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.congruenceCondition_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:23:18.2969+00:00
-- url     : https://prove2.me/submissions/eff300e6-7d64-4bfa-aa90-131ece90e76c

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_7e.hex_a0.Thm_GlobalTheory_KZ_StabHecke_zmod_eq_one_iff
import Theorems.hex_83.hex_67.Thm_GlobalTheory_KZ_StabHecke_isCoprime_of_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.StabHecke
theorem _root_.solution {N l : ℕ} {γ : SL(2, ℤ)} (h : γ ∈ Gam N l) : PP N l (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp h
  rw [CongruenceSubgroup.Gamma1_mem] at h1
  rw [CongruenceSubgroup.Gamma0_mem] at h2
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rw [Matrix.det_fin_two] at this; exact this
  have hl : (l : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  exact ⟨(zmod_eq_one_iff N _).mp h1.1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1.2.2, hl,
    isCoprime_of_det hdet hl⟩
end GlobalTheory.KZ.StabHecke
