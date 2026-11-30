-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.integral_finiteIdele_prod_local_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:48:33.997893+00:00
-- url     : https://prove2.me/submissions/52f522ab-5571-48df-8b63-fe27756bf7a0

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Theorems.hex_27.hex_23.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteIdele_local_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Fv : ∀ v : S, (v.1.adicCompletion K)ˣ → ℂ)
    (hFv : ∀ v, Integrable (Fv v) (multHaar (v.1.adicCompletion K)))
    {G : (FiniteAdeleRing (𝓞 K) K)ˣ → ℂ} (hGm : Measurable G)
    (hG : ∀ b b', (∀ w ∉ S, finUnitAt w b = finUnitAt w b') → G b = G b')
    (hGi : Integrable ((finUnitsAt S ⁻¹' intUnitsAtS S).indicator G) (finiteIdeleMeasure K)) :
    Integrable (fun b ↦ (∏ v : S, Fv v (finUnitAt v.1 b)) * G b) (finiteIdeleMeasure K) ∧
      ∫ b, (∏ v : S, Fv v (finUnitAt v.1 b)) * G b ∂finiteIdeleMeasure K =
        (∏ v : S, ∫ a, Fv v a ∂multHaar (v.1.adicCompletion K)) *
          ∫ b, (finUnitsAt S ⁻¹' intUnitsAtS S).indicator G b ∂finiteIdeleMeasure K := by
  have hF : Integrable (fun a : (v : S) → (v.1.adicCompletion K)ˣ ↦ ∏ v : S, Fv v (a v))
      (multHaarS S) := Integrable.fintype_prod_dep hFv
  have h := integral_finiteIdele_local_mul hF hGm hG hGi
  rw [integral_fintype_prod_eq_prod] at h
  exact h
end GroundTheory.Automorphic.GodementSection
