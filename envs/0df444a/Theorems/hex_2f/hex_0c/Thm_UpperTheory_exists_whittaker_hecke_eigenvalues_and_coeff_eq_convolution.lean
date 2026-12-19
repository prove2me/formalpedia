-- Prove2me | Theorems.hex_2f.hex_0c.Thm_UpperTheory_exists_whittaker_hecke_eigenvalues_and_coeff_eq_convolution
-- name    : UpperTheory.exists_whittaker_hecke_eigenvalues_and_coeff_eq_convolution
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:48:30.77667+00:00
-- url     : https://prove2.me/theorems/2f0cf74a-24ec-5de7-9c10-cdb07ca59279
-- title:
--   Upper Theory: exists whittaker hecke eigenvalues and coeff eq convolution
-- statement:
--   The Upper Theory construction uses the exists whittaker hecke eigenvalues and coeff eq convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsWhittakerHeckeEigenvaluesAndCoeffEqConvolu.lean#L24-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsWhittakerHeckeEigenvaluesAndCoeffEqConvolu.lean#L24-L111

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_ad.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerFunctionContinuousBoundedEquivariant
import Definitions.hex_e0.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_InertOrSplitOfGoodDeltaRat
import Definitions.hex_99.hex_f6.Def_Development_AutomorphicArithmetic_WhittakerHecke_HeightOneSpectrumRatCorrespondPrimes
import Definitions.hex_28.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleOfNatMulAndPrimePow
import Definitions.hex_3b.hex_ac.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsMultiplicativeOfPrimePowerValues
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicArithmetic_WhittakerHecke_KAtDiagIdeleOfNatMulRotationOfNotDvd
import Definitions.hex_2d.hex_86.Def_Development_AutomorphicArithmetic_WhittakerHecke_EqConvolutionSquareIndicatorOfEulerFactors
import Definitions.hex_65.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAtInertPlace
import Definitions.hex_c1.hex_95.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAtSplitPlace
import Definitions.hex_cd.hex_72.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAndCoeffEqConvolu
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_3d.hex_ff.Thm_Formalism_L2_DIV_DivisionPackageKernel_pin
import Theorems.hex_7f.hex_29.Thm_Formalism_L2_DIV_EvTie3_pin
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_82.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_rot
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.exists_whittaker_hecke_eigenvalues_and_coeff_eq_convolution :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (D : Dat ℚ E) (P : CuspSub E 2) (ω χ : HChar ℚ),
        CenN P ω → Unit1 ω → (∀ a, (χ.1 a * ω.1 a) ^ 2 = 1) → ∀ (L N : ℕ), ChOk χ L → ∀ φ, admitted D ω φ → Gd D P L N φ → ∀ a, IsAs P χ N a → ∃ μ : ℕ → ℂ,
        (∀ n, 0 < n → n.Coprime N → ∀ r t : ℝ, r ≠ 0 →
          Wo D φ (em E (aE (iy r * pin n) * rot t)) = μ n * Wo D φ (em E (aE (iy r) * rot t))) ∧
        ((∃ r t : ℝ, r ≠ 0 ∧ Wo D φ (em E (aE (iy r) * rot t)) ≠ 0) → ∀ n, n ≠ 0 → a n = LSeries.convolution (bN N χ μ) (sqN N) n) := by sorry
