-- Prove2me | solution 1 for GroundTheory.Global.tendsto_mul_tateZetaAt_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:17:20.140805+00:00
-- url     : https://prove2.me/submissions/d30310b0-fba5-45a6-8e67-520203750d92

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_29.hex_e4.Thm_GroundTheory_Global_archExponent_eq_of_forall
import Theorems.hex_ce.hex_79.Thm_GroundTheory_Global_tateZetaAt_eq
import Theorems.hex_b6.hex_85.Thm_GroundTheory_Global_thetaConstant_eq_volume
import Theorems.hex_d7.hex_07.Thm_GroundTheory_Global_tendsto_add_const_nhdsNE
import Theorems.hex_43.hex_e0.Thm_GroundTheory_Global_forall_normOne_eq_one_of_forall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
variable {χ : HeckeCharacter K} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) :
    Tendsto (fun s ↦ (s + (τ : ℂ) * I) * tateZetaAt w F χ s) (𝓝[≠] (-((τ : ℂ) * I)))
      (𝓝 (-(((normOneClassMeasure K Set.univ).toReal : ℂ) * F 0))) := by
  rw [tateZetaAt_eq w hF, archExponent_eq_of_forall hτ w]
  set P := thetaPair w hF χ
  have h := P.Λ_residue_zero
  have hf₀ : P.f₀ = ((normOneClassMeasure K Set.univ).toReal : ℂ) * F 0 :=
    thetaConstant_eq_volume (forall_normOne_eq_one_of_forall hτ) F
  rw [hf₀] at h
  have ht := tendsto_add_const_nhdsNE (-((τ : ℂ) * I)) ((τ : ℂ) * I)
  rw [neg_add_cancel] at ht
  exact h.comp ht
end GroundTheory.Global
