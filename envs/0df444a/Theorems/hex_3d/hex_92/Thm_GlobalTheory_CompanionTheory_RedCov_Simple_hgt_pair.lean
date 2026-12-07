-- Prove2me | Theorems.hex_3d.hex_92.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_hgt_pair
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.hgt_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:38:23.388677+00:00
-- url     : https://prove2.me/theorems/3d92580e-cdc5-5a8b-a14b-9710b5cbbd7c
-- title:
--   Simple: hgt pair
-- statement:
--   The Simple construction uses the hgt pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionTheoryLowerBound.lean#L125-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionTheoryLowerBound.lean#L125-L164

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_76.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicTensorRationalApproximationStatement
import Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBoundStatement
import Definitions.hex_4c.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicBoxCompactStatement
import Definitions.hex_f2.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicNormBoundedStatement
import Definitions.hex_a0.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryLowerBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_b8.hex_a0.Thm_PositivityTheory_ThKEst_Sieg_rId_inf
import Theorems.hex_e7.hex_e4.Thm_PositivityTheory_ThKEst_Sieg_rId_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' rId_snd rId_inf)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin (r + 1)) E} {a : (Fin (r + 1) → ℝ) → GAd σ J}

theorem GlobalTheory.CompanionTheory.RedCov.Simple.hgt_pair [IsTotallyReal F] (ha : IsTorus σ J X Y a) {ω : GAd σ J}
    {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (AF F ⊗[F] E)} (hB : B.BlockTriangular id)
    (eB : (matHom _ σ J ω⁻¹).1 * adMat F X = adMat F X * B) (s : Fin (r + 1) → ℝ) (κ : GAd σ J)
    {j : Fin (r + 1)} (hj : j.val = 1) (q : ℕ) (c : E) {b : AF F ⊗[F] E} (hb : B 0 0 * b = B 0 j) (t : ℝ) :
    hgt σ J (ω * a s * κ) ((q : E) • Xᵀ j - c • Xᵀ 0) =
      Real.exp (Module.finrank ℚ F * t) * hv ((matHom _ σ J κ⁻¹).1 *ᵥ
        ((B 0 0 * (algebraMap (AF F) (AF F ⊗[F] E) (rId F (-s 0 - t)) *
            ((q : AF F ⊗[F] E) * b - inclR (F := F) (AF F) c))) • ratV F (Xᵀ 0) +
          (B j j * algebraMap (AF F) (AF F ⊗[F] E) ((q : AF F) * rId F (-s j - t))) • ratV F (Xᵀ j))) := by sorry
