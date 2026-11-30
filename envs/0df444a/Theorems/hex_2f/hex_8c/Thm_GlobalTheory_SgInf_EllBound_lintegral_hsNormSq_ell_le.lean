-- Prove2me | Theorems.hex_2f.hex_8c.Thm_GlobalTheory_SgInf_EllBound_lintegral_hsNormSq_ell_le
-- name    : GlobalTheory.SgInf.EllBound.lintegral_hsNormSq_ell_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:53:18.672956+00:00
-- url     : https://prove2.me/theorems/2f8cb09e-28f2-5f63-a6e2-caade0ce062a
-- title:
--   Ell Bound: lintegral hs Norm Sq ell le
-- statement:
--   The Ell Bound construction uses the lintegral hs Norm Sq ell le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralHsNormSqMatrixCoeffLeFormalDegree.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralHsNormSqMatrixCoeffLeFormalDegree.lean#L20-L44

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IintEqEllStatement
import Definitions.hex_64.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHsNormSqDoubleCosetLeFatouStatement
import Definitions.hex_fd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHsNormSqMatrixCoeffLeFormalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.EllBound

theorem GlobalTheory.SgInf.EllBound.lintegral_hsNormSq_ell_le : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [CompleteSpace Wq] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)) (z' : Fin (2 * r + k + 1) → ℂ) (c' : Fin r → ℂ) (π' : Mat k r → (Wq →L[ℂ] Wq)) (μS' : Measure (Mt k r)) , Std σ w a μG d → Side z π μS → Side z' π' μS' → ∀ ν : Measure (Mt k r), IsDis (Greg k r z z') μG μS μS' ν → ∀ (l : H → Wp) (l' : H → Wq), IsEll z (psiGen k r z c) π μS σ (DD σ w) l → IsEll z' (psiGen k r z' c') π' μS' σ (DD σ w) l' → ∫⁻ γ, ENNReal.ofReal (hsNormSq ((d : ℂ) • OO μG (fun x => l (σ x w)) (fun x => l' (σ x w)) (Matrix.of γ))) ∂ν ≤ ENNReal.ofReal d⁻¹ := by sorry
