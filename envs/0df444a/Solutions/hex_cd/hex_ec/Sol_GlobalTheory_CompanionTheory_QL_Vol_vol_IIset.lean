-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QL.Vol.vol_IIset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:46.673533+00:00
-- url     : https://prove2.me/submissions/7162a0c0-8ee6-4106-89d5-0101120f4baa

import Mathlib
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_60.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixHaarRightTranslateStatement
import Definitions.hex_4d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasureUniformizerMultipleMatrices
import Theorems.hex_f3.hex_38.Thm_GlobalTheory_CompanionTheory_QL_Vol_coe_scalarInvGL
import Theorems.hex_50.hex_e4.Thm_GlobalTheory_CompanionTheory_QL_Vol_preimage_intMat_eq
import Theorems.hex_1c.hex_31.Thm_GlobalTheory_T_matrix_additive_haar_normalized
import Theorems.hex_9f.hex_2e.Thm_GlobalTheory_T_matrix_haar_right_translate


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.Vol
namespace GlobalTheory.CompanionTheory.QL.Vol
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}, LF O ϖ nrm q → ∀ n m : ℕ, ∀ (dx : Measure (Matrix (Fin n) (Fin m) F)), dx.IsAddLeftInvariant → dx (intMat O n m) = 1 → dx (IIset O ϖ : Set (Matrix (Fin n) (Fin m) F)) = ENNReal.ofReal ((q : ℝ) ^ (-((n * m : ℕ) : ℤ))) := by
  intro F _ _ _ _ _ _ O ϖ nrm q hL n m dx hinv hone
  obtain ⟨hB, hOpen, -, -, -, -⟩ := GlobalTheory.T.matrix_additive_haar_normalized hL n m
  have hscale := (GlobalTheory.T.matrix_haar_right_translate hL n m dx hinv hone).1 (scalarInvGL m ϖ hL.ne)
  have hcont : Continuous (fun x : Matrix (Fin n) (Fin m) F =>
      x * ((scalarInvGL m ϖ hL.ne : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)) :=
    continuous_id.matrix_mul continuous_const
  have hmap := congrArg (fun μ : Measure (Matrix (Fin n) (Fin m) F) => μ (intMat O n m)) hscale
  rw [Measure.map_apply hcont.measurable hOpen.measurableSet, preimage_intMat_eq O hL.ne n m] at hmap
  rw [hmap, Measure.smul_apply, hone, smul_eq_mul, mul_one]
  congr 1
  rw [coe_scalarInvGL, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_pow, map_inv₀, hL.nrm_pi, inv_inv, ← inv_pow, ← pow_mul, _root_.zpow_neg, zpow_natCast, inv_pow, mul_comm m n]
end GlobalTheory.CompanionTheory.QL.Vol
