-- Prove2me | Theorems.hex_1f.hex_ad.Thm_GlobalTheory_AV_KerPart_crt_unique
-- name    : GlobalTheory.AV.KerPart.crt_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:30:47.047042+00:00
-- url     : https://prove2.me/theorems/1fadc5ff-e96c-5f23-86f1-2434a4319ee8
-- title:
--   Ker Part: crt unique
-- statement:
--   The Ker Part construction uses the crt unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelPartMulOfCoprimeAbelianVariety.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelPartMulOfCoprimeAbelianVariety.lean#L24-L36

import Mathlib
import Definitions.hex_af.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKerIdealDvd
import Definitions.hex_6a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelPartMulOfCoprimeAbelianVariety
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.KerPart
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.MonObj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.KerPart

theorem GlobalTheory.AV.KerPart.crt_unique {G : Type} [CommGroup G] {a b : ℕ} {u v : ℤ} (huv : u * a + v * b = 1) {y₁ y₂ : G}
    (h₁ : y₁ ^ a = 1) (h₂ : y₂ ^ b = 1) : (y₁ * y₂) ^ (v * b) = y₁ ∧ (y₁ * y₂) ^ (u * a) = y₂ := by sorry
