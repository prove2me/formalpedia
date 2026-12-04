-- Prove2me | Theorems.hex_1c.hex_36.Thm_GlobalTheory_HatNF_MirrorLift_mulE_prod_apply
-- name    : GlobalTheory.HatNF.MirrorLift.mulE_prod_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:12:36.00259+00:00
-- url     : https://prove2.me/theorems/1c36cd73-05f3-5819-a598-b9cce6b12b76
-- title:
--   Mirror Lift: mul E prod apply
-- statement:
--   The Mirror Lift construction uses the mul E prod apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolynomialLiftDualOperatorCombination.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolynomialLiftDualOperatorCombination.lean#L100-L107

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperatorStatement
import Definitions.hex_90.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetConjugateTopCoefficientStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinorStatement
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnitStatement
import Definitions.hex_93.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RightOperatorDualMemOfInfiniteStatement
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualMatrixFrameFvecStatement
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_81.hex_cb.Thm_Formalism_FourierDecayAlt_TL_PT_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}

theorem GlobalTheory.HatNF.MirrorLift.mulE_prod_apply (hD : IsOpen D) : ∀ {p : ℕ} (φ : Fin p → Q.Mx k r → ℂ) (_ : ∀ j, ContDiffOn ℝ ∞ (φ j) D)
    (F : (levData E 0 hD).V) {g : Q.Mx k r} (_ : g ∈ Q.Glev k r 0 ∩ D),
    (((List.ofFn fun j => mulE E hD (φ j)).prod F : (levData E 0 hD).V) : Q.Mx k r → E) g =
      (∏ j, φ j g) • (F : Q.Mx k r → E) g
  := by sorry
