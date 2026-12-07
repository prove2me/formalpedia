-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.wh_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:41.318196+00:00
-- url     : https://prove2.me/submissions/1446adde-13e5-440e-bf54-d3035e7d9f37

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
import Theorems.hex_f9.hex_20.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_continuous_unipotentGL2
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_a6.hex_df.Thm_GroundTheory_Global_continuous_adelicChar
import Theorems.hex_24.hex_a4.Thm_GroundTheory_Global_isCompact_closure_fundamentalSetInfinite
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
theorem _root_.solution {φ : G2 → ℂ} (hφ : Continuous φ) (g : G2) :
    IntegrableOn (fun x => φ (uni2 x * g) * (adelicChar ℚ (-x) : ℂ)) (fundamentalSet ℚ)
      (adeleMeasure ℚ) := by
  obtain ⟨C, hC, hCs⟩ : ∃ C : Set 𝔸[ℚ], IsCompact C ∧ fundamentalSet ℚ ⊆ C :=
    ⟨closure (fundamentalSetInfinite ℚ) ×ˢ
      (integralFiniteAdeles (𝓞 ℚ) ℚ : Set (FiniteAdeleRing (𝓞 ℚ) ℚ)),
      (isCompact_closure_fundamentalSetInfinite ℚ).prod (isCompact_integralFiniteAdeles ℚ),
      Set.prod_mono subset_closure le_rfl⟩
  have hc : Continuous fun x : 𝔸[ℚ] => φ (uni2 x * g) * (adelicChar ℚ (-x) : ℂ) :=
    (hφ.comp (continuous_unipotentGL2.mul continuous_const)).mul
      (continuous_subtype_val.comp (continuous_adelicChar.comp continuous_neg))
  exact (hc.continuousOn.integrableOn_compact hC).mono_set hCs
end GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
