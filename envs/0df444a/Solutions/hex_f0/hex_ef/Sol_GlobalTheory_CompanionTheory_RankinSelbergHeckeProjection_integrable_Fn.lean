-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.integrable_Fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:56.804596+00:00
-- url     : https://prove2.me/submissions/4be27713-4a02-4aaf-b892-e9a9a58b6791

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
import Theorems.hex_aa.hex_bf.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_continuous_Fn
import Theorems.hex_39.hex_08.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_norm_Fn_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
namespace GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
theorem _root_.solution {φ : G2 → ℂ} {C : ℝ} (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ C)
    {μ : Measure G2} {s : Set G2} (hs : μ s < ∞) (c : HeckeCharacter ℚ) (u u' : G2) :
    IntegrableOn (Fn φ c u u') s μ :=
  Measure.integrableOn_of_bounded hs.ne (continuous_Fn hc c u u').aestronglyMeasurable
    (Eventually.of_forall (norm_Fn_le hb c u u'))
end GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
