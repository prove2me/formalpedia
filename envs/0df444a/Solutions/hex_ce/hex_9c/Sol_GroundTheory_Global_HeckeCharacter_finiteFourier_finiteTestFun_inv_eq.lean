-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteFourier_finiteTestFun_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:59.843897+00:00
-- url     : https://prove2.me/submissions/c4a430b7-760f-4b59-ac2d-d7b746249c7c

import Mathlib
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Theorems.hex_a8.hex_de.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_mul_finiteAdelicChar_eq
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Automorphic_GodementSection_finiteComponent_awayPart
import Theorems.hex_5f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteAdele_local_awayIntegral
import Theorems.hex_19.hex_b6.Thm_GroundTheory_Automorphic_GodementSection_mem_awayIntegral
import Theorems.hex_ad.hex_ac.Thm_GroundTheory_Automorphic_GodementSection_partAt_mul_awayPart
import Theorems.hex_8a.hex_d4.Thm_GroundTheory_Automorphic_GodementSection_toIdele_ofFinite_partAt
import Theorems.hex_8d.hex_d1.Thm_GroundTheory_Global_HeckeCharacter_integrable_finiteTest_mul_localAdelicChar
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar adeleAtS awayIntegral mem_awayIntegral
  integral_finiteAdele_local_awayIntegral haarS partAt awayPart partAt_mul_awayPart
  toIdele_ofFinite_partAt finiteComponent_awayPart)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
variable {χ}
variable (χ)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {δ : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hδ : toFractionalIdeal (ofFinite δ) = idealUnit χ.conductor χ.conductor_ne_bot * differentUnit) :
    finiteFourier K χ.finiteTestFun ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) =
      (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℂ) *
        ∏ v : χ.conductorPrimes, ∫ y, χ.finiteTest v.1 y *
          (localAdelicChar K v.1
            (((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v.1 * y) : ℂ)
          ∂haarIntegers (v.1.adicCompletion K) := by
  set S := χ.conductorPrimes
  set e : FiniteAdeleRing (𝓞 K) K := ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K)
  set g : (v : S) → v.1.adicCompletion K → ℂ := fun v y ↦
    χ.finiteTest v.1 y * (localAdelicChar K v.1 (e v.1 * y) : ℂ)
  have hF : Integrable (fun a : (v : S) → v.1.adicCompletion K ↦ ∏ v : S, g v (a v)) (haarS S) :=
    Integrable.fintype_prod_dep fun v ↦ χ.integrable_finiteTest_mul_localAdelicChar v.1 (e v.1)
  obtain ⟨-, h⟩ := integral_finiteAdele_local_awayIntegral hF
  have hpt : ∀ x : FiniteAdeleRing (𝓞 K) K, χ.finiteTestFun x * (finiteAdelicChar K (x * e) : ℂ) =
      (∏ v : S, g v (x v.1)) * (awayIntegral S : Set (FiniteAdeleRing (𝓞 K) K)).indicator 1 x :=
    fun x ↦ χ.finiteTestFun_mul_finiteAdelicChar_eq hδ x
  rw [finiteFourier, integral_congr_ae (Filter.Eventually.of_forall hpt),
    ← integral_fintype_prod_eq_prod]
  exact h
end GroundTheory.Global.HeckeCharacter
