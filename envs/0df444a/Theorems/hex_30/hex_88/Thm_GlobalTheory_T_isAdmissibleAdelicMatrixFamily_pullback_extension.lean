-- Prove2me | Theorems.hex_30.hex_88.Thm_GlobalTheory_T_isAdmissibleAdelicMatrixFamily_pullback_extension
-- name    : GlobalTheory.T.isAdmissibleAdelicMatrixFamily_pullback_extension
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:01:55.120227+00:00
-- url     : https://prove2.me/theorems/3088e627-6e41-54aa-bd4e-7a749ef8b06c
-- title:
--   T: is Admissible Adelic Matrix Family pullback extension
-- statement:
--   The T construction uses the is Admissible Adelic Matrix Family pullback extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdmissibleAdelicMatrixFamilyPullbackExtensionStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdmissibleAdelicMatrixFamilyPullbackExtensionStatement.lean#L10-L12

import Mathlib
import Definitions.hex_4e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtension
import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_2c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAdmissibleAdelicMatrixFamily_pullback_extension : ∀ (k F E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E], IsFF k F →
  ∀ ρ : Place k E → Place k F, IsRes ρ → ∀ (n : ℕ) (g : Place k F → Matrix (Fin n) (Fin n) F), admitted g → admitted (pullAd ρ g) ∧ deg (pullAd ρ g) = Module.finrank F E * deg g ∧ (∀ w : Fin n → F, w ≠ 0 → degLine (pullAd ρ g) (fun i => algebraMap F E (w i)) = Module.finrank F E * degLine g w) ∧ ∀ b : ℝ, LinesLE g b → LinesLE (pullAd ρ g) (b * Module.finrank F E) := by sorry
