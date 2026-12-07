-- Prove2me | Theorems.hex_26.hex_48.Thm_GlobalTheory_CompanionTheory_LFUDom_unramified_vector_rep_formula
-- name    : GlobalTheory.CompanionTheory.LFUDom.unramified_vector_rep_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:51:14.230114+00:00
-- url     : https://prove2.me/theorems/26484060-d8f2-5002-b660-ba6b790e6c2c
-- title:
--   LFUDom: unramified vector rep formula
-- statement:
--   The LFUDom construction uses the unramified vector rep formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDominantEvaluation.lean#L142-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDominantEvaluation.lean#L142-L156

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_22.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeGlTwoTranslateStatement
import Definitions.hex_d5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralZeroStatement
import Definitions.hex_03.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralValueStatement
import Definitions.hex_c8.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductSupportStatement
import Definitions.hex_da.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegralStatement
import Definitions.hex_c2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightCosetDecompositionStatement
import Definitions.hex_5f.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExistsStatement
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowRepsDistinctCosetsStatement
import Definitions.hex_0d.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DigitCharacterSumValuesStatement
import Definitions.hex_d9.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRowRepFactorizationStatement
import Definitions.hex_fc.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHoldsStatement
import Definitions.hex_74.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTorusValueFormulaHoldsStatement
import Definitions.hex_6c.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterUniformizerPowerStatement
import Definitions.hex_46.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetTorusPowerStatement
import Definitions.hex_13.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetRowRepStatement
import Definitions.hex_e1.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerZpowMemIntegersIffStatement
import Definitions.hex_51.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDominantEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
local notation "ϖ" => (GLnLocal.uniformizer F : F)

theorem GlobalTheory.CompanionTheory.LFUDom.unramified_vector_rep_formula {ψ : AddChar F Circle} (hψ : IsStd ψ) (ν : Fˣ →* ℂˣ) (l : Fin 3 → ℤ) (i j : ℕ)
    (c : Fin j → 𝓀[F]) :
    f1 ψ ν l (rowRep i j c) = if (j : ℤ) ≤ l 1 - l 2 then
      ((ψ (-(digitSum F j c) * ϖ ^ (l 0 - l 1 - i)) : Circle) : ℂ) *
        s2 ψ ν (torusPow F 2 ![l 0 - i, l 1 - j]) * Cc ψ l i j else 0 := by sorry
