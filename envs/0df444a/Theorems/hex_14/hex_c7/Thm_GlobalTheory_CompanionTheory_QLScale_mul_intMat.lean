-- Prove2me | Theorems.hex_14.hex_c7.Thm_GlobalTheory_CompanionTheory_QLScale_mul_intMat
-- name    : GlobalTheory.CompanionTheory.QLScale.mul_intMat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:05:52.349888+00:00
-- url     : https://prove2.me/theorems/14c7c60f-3ffb-4899-9b41-6a449123b859
-- title:
--   QLScale: mul int Mat
-- statement:
--   The QLScale construction uses the mul int Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MatrixHaarRightTranslate.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MatrixHaarRightTranslate.lean#L61-L68

import Mathlib
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_35.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CartanDecompositionGeneralLinearStatement
import Definitions.hex_e6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDetStatement
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_4a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixHaarRightTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QLScale
open scoped ENNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}

theorem GlobalTheory.CompanionTheory.QLScale.mul_intMat {n m : ℕ} {x : Matrix (Fin n) (Fin m) F} {g : Matrix (Fin n) (Fin n) F}
    (hg : IsInt O g) (hx : x ∈ intMat O n m) : g * x ∈ intMat O n m := by sorry
