-- Prove2me | Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_StabHecke_mem_Gam_of_mul
-- name    : GlobalTheory.KZ.StabHecke.mem_Gam_of_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:45.08815+00:00
-- url     : https://prove2.me/theorems/15fca680-7fdf-58da-9491-8d2a01917ff1
-- title:
--   Stab Hecke: mem Gam of mul
-- statement:
--   The Stab Hecke construction uses the mem Gam of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeLetterPreservesBasisSet.lean#L65-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeLetterPreservesBasisSet.lean#L65-L98

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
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

theorem GlobalTheory.KZ.StabHecke.mem_Gam_of_mul (N l : ℕ) (g : SL(2, ℤ)) (α m : Matrix (Fin 2) (Fin 2) ℤ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * α = m) (hα1 : (N : ℤ) ∣ α 1 0) (hα2 : (l : ℤ) ∣ α 1 0)
    (hα3 : IsCoprime (α 0 0) N) (hα4 : IsCoprime (α 0 0) l) (hm1 : (N : ℤ) ∣ m 0 0 - α 0 0)
    (hm2 : (N : ℤ) ∣ m 1 0) (hm3 : (l : ℤ) ∣ m 1 0) : g ∈ Gam N l := by sorry
