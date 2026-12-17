-- Prove2me | Theorems.hex_2d.hex_8a.Thm_GlobalTheory_HSAmp_CoefTorus_coeff_le_of_torus_bound
-- name    : GlobalTheory.HSAmp.CoefTorus.coeff_le_of_torus_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:55:13.164689+00:00
-- url     : https://prove2.me/theorems/2d8a54b4-bfda-592e-aeda-d79b87b590ac
-- title:
--   Coef Torus: coeff le of torus bound
-- statement:
--   The Coef Torus construction uses the coeff le of torus bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBound.lean#L76-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBound.lean#L76-L114

import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.CoefTorus

theorem GlobalTheory.HSAmp.CoefTorus.coeff_le_of_torus_bound : ∀ (D q : ℕ) (T : MvPolynomial (Fin (D + 1)) ℤ) (M : ℝ), T.IsHomogeneous q →
    (∀ z : Fin (D + 1) → ℂ, z 0 = 1 → (∀ l, ‖z l‖ = 1) → ‖aeval z T‖ ≤ M) →
    ∀ α, |((coeff α T : ℤ) : ℝ)| ≤ M := by sorry
