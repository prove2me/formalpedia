-- Prove2me | solution 1 for GroundTheory.Global.forall_normOne_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:24:13.213732+00:00
-- url     : https://prove2.me/submissions/d12ef09f-d946-4ae0-942f-ffe8e5528fc1

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_e2.hex_6f.Thm_GroundTheory_Global_archExponent_spec
import Theorems.hex_ae.hex_2a.Thm_GroundTheory_Global_IdeleGroup_mem_normOneSubgroup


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
namespace GroundTheory.Global
theorem _root_.solution (χ : HeckeCharacter K) :
    (∀ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) = 1) ↔
      ∃ τ : ℝ, ∀ x : IdeleGroup K,
        (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by
  constructor
  · intro h
    let w : InfinitePlace K := Classical.arbitrary _
    refine ⟨archExponent w χ, fun x ↦ ?_⟩
    have hv : (moduleSection w (ideleModule K x))⁻¹ * x ∈ normOneSubgroup K := by
      rw [normOneSubgroup, MonoidHom.mem_ker, map_mul, map_inv, ideleModule_moduleSection,
        inv_mul_cancel]
    have hx : x = moduleSection w (ideleModule K x) * ((moduleSection w (ideleModule K x))⁻¹ * x) :=
      (mul_inv_cancel_left _ _).symm
    conv_lhs => rw [hx]
    rw [map_mul, Circle.coe_mul, archExponent_spec,
      show χ.toIdele ((moduleSection w (ideleModule K x))⁻¹ * x) = 1 from h ⟨_, hv⟩, Circle.coe_one,
      mul_one]
  · rintro ⟨τ, hτ⟩ v
    refine Circle.ext ?_
    have hv : (ideleModule K (v : IdeleGroup K) : ℝ) = 1 := mem_normOneSubgroup.1 v.2
    rw [hτ, hv, ofReal_one, one_cpow, Circle.coe_one]
end GroundTheory.Global
