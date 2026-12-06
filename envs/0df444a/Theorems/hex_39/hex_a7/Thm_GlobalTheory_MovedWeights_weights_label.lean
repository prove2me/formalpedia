-- Prove2me | Theorems.hex_39.hex_a7.Thm_GlobalTheory_MovedWeights_weights_label
-- name    : GlobalTheory.MovedWeights.weights_label
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:28.57135+00:00
-- url     : https://prove2.me/theorems/39a75b4c-f425-5da3-8a9c-7294bd8ddcde
-- title:
--   Moved Weights: weights label
-- statement:
--   The Moved Weights construction uses the weights label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientConjugateThetaForm.lean#L260-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientConjugateThetaForm.lean#L260-L351

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
import Definitions.hex_e4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftInfinityTypesAtRealPlace
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_f3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientConjugateThetaForm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MovedWeights
open GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes

theorem GlobalTheory.MovedWeights.weights_label (D : D7) (i : Fin D.R.m) (τ : D.what₂.Tau) (p q : ℕ) (hp : p = pS D i τ) (hq : q = qS D i τ)
    (lam : Fin (Wc D i).rank → ℝ) (ε : Fin (Wc D i).rank → Bool)
    (hen : IsEnum (Formalism.L2.NTheta.holPar p q (Formalism.L2.NTheta.kapW (D.hc τ) p q)) lam ε) :
    ∃ x₁ x₂ x₃ : ℤ, (x₁ : ℚ) = -(D.hc τ).e i + ((Vc D i).rank : ℚ) / 2 ∧
      (x₂ : ℚ) = -(D.hc τ).e i - ((Vc D i).rank : ℚ) / 2 ∧
      (x₃ : ℚ) = -(((p : ℚ) - q) / 2 + (-(D.hc τ).e i + -(1 / 2))) ∧
      (∀ a, Formalism.QuantumDeterminants.lowK ε lam a = (wtK p (aPl D i p τ) (aMi D i p q τ) x₁ x₂ a : ℝ)) ∧
      (∀ j : Fin (Vc D i).rank, wtU p q (aPl D i p τ) (aMi D i p q τ) x₃ j =
        -(Bridge.lamLdef (D := D) (Vc D i).rank ((i : ℕ) + 1) τ).w j) ∧
      p + q = (Wc D i).rank ∧ (∀ a, ε a = decide ((a : ℕ) < p)) ∧
      (∀ a b, a ≤ b → b < p → aPl D i p τ b ≤ aPl D i p τ a) ∧
      ∀ a b, a ≤ b → b < q → aMi D i p q τ b ≤ aMi D i p q τ a := by sorry
