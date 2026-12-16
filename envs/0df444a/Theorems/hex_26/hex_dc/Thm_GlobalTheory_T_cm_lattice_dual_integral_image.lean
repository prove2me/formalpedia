-- Prove2me | Theorems.hex_26.hex_dc.Thm_GlobalTheory_T_cm_lattice_dual_integral_image
-- name    : GlobalTheory.T.cm_lattice_dual_integral_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:38:02.688684+00:00
-- url     : https://prove2.me/theorems/26dcd4f6-6a7a-54e9-92d1-9e2b431a1b3b
-- title:
--   T: cm lattice dual integral image
-- statement:
--   The T construction uses the cm lattice dual integral image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeDualIntegralImageStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeDualIntegralImageStatement.lean#L9-L13

import Mathlib
import Definitions.hex_72.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDualIntegralImage
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDualIntegralImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_lattice_dual_integral_image : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (Φ : E →ₗ[ℚ] (Fin n → ℂ)) (L : Set E) (ρ : ℝ), ρ ≠ 0 →
    Submodule.span ℝ (Φ '' L) = ⊤ →
    (∀ x y : E, ∃ q : ℚ, (∑ j, (ρ : ℂ) * Φ x j * starRingEnd ℂ (Φ y j)).im = q) →
    ∀ w : Fin n → ℂ, (∀ x ∈ L, ∃ m : ℤ, (∑ j, (ρ : ℂ) * w j * starRingEnd ℂ (Φ x j)).im = m) → ∃ x : E, w = Φ x := by sorry
