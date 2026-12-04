-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.map_units_mul_finiteAdeleMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:09:02.999938+00:00
-- url     : https://prove2.me/submissions/b3de01d7-546b-4a5e-a917-8a570730f271

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Theorems.hex_29.hex_51.Thm_GroundTheory_Global_map_mul_left_finiteAdeleMeasure
import Theorems.hex_3a.hex_ec.Thm_GroundTheory_Global_norm_eq_one_of_isIntegralUnitAt
import Theorems.hex_bc.hex_9c.Thm_GroundTheory_Global_units_mul_inv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (u : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hu : ∀ v, Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) = 1) :
    (finiteAdeleMeasure K).map (fun x ↦ (u : FiniteAdeleRing (𝓞 K) K) * x) = finiteAdeleMeasure K := by
  rw [map_mul_left_finiteAdeleMeasure]
  have h1 : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v‖₊) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦ by
      have hmul := units_mul_inv_apply u v
      have hinv : Valued.v (((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v) = 1 := by
        have := congrArg Valued.v hmul
        rwa [map_mul, hu v, one_mul, map_one] at this
      have hi : IsIntegralUnitAt u⁻¹ v :=
        ⟨(mem_adicCompletionIntegers _ _ _).2 hinv.le,
          (mem_adicCompletionIntegers _ _ _).2 (by rw [inv_inv, hu v])⟩
      rw [← NNReal.coe_eq_one, coe_nnnorm]
      exact norm_eq_one_of_isIntegralUnitAt hi
  rw [h1, ENNReal.coe_one, one_smul]
end GroundTheory.Global.HeckeCharacter
