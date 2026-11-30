-- Prove2me | Theorems.hex_1d.hex_45.Thm_GlobalTheory_Hk_UDia_key
-- name    : GlobalTheory.Hk.UDia.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:18.437862+00:00
-- url     : https://prove2.me/theorems/1d45fd25-65ce-498e-b94a-6aafec8e8078
-- title:
--   UDia: key
-- statement:
--   The UDia construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean#L31-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean#L31-L102

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.UDia

theorem GlobalTheory.Hk.UDia.key {N l q : ℕ} {k : ℤ} (f : ModularForm (GlobalTheory.Hk.lev N l) k) (ρ : SL(2, ℤ))
    (hcN : ((ρ 1 0 : ℤ) : ZMod (N * l)) = 0) (hq : 0 < q) (j j' : ℕ) (Y : ℤ)
    (hY : ρ 0 1 = ρ 0 0 * j + j * j' * ρ 1 0 - j' * ρ 1 1 - q * Y) (τ : ℍ) :
    (⇑f ∣[k] ρ) (ofComplex (((τ : ℂ) + j) / q)) =
      f (ofComplex ((((ρ • τ : ℍ) : ℂ) + j') / q)) * denom ρ τ ^ (-k) := by sorry
