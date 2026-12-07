-- Prove2me | solution 1 for GroundTheory.Global.le_hilbertClassField_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:30.508606+00:00
-- url     : https://prove2.me/submissions/0871a239-8757-4187-bf75-17a21d3aef50

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Theorems.hex_b0.hex_df.Thm_GroundTheory_Global_range_ideleClassNorm_hilbertClassField
import Theorems.hex_de.hex_f0.Thm_GroundTheory_Global_isUnramifiedEverywhere_hilbertClassField
import Theorems.hex_bc.hex_ef.Thm_GroundTheory_Global_IsUnramifiedEverywhere_of_le
import Theorems.hex_3a.hex_4f.Thm_GroundTheory_Global_Modulus_congruenceSubgroup_one
import Theorems.hex_0b.hex_9a.Thm_GroundTheory_Global_Modulus_exponent_eq_zero_iff
import Theorems.hex_2a.hex_ed.Thm_GroundTheory_Global_Modulus_mem_congruenceSubgroup
import Theorems.hex_1a.hex_2d.Thm_GroundTheory_Global_ideleSymbol_eq_one_of_isUnramifiedEverywhere
import Theorems.hex_24.hex_cb.Thm_GroundTheory_Global_mem_unitsLevel
import Theorems.hex_c6.hex_8c.Thm_GroundTheory_LocalField_IsTameSubextension_of_le
import Theorems.hex_85.hex_bd.Thm_GroundTheory_LocalField_IsUnramified_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global
theorem _root_.solution (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    L ≤ hilbertClassField K Ω ↔ IsUnramifiedEverywhere K L := by
  constructor
  · intro hle
    exact (isUnramifiedEverywhere_hilbertClassField K Ω).of_le hle
  · intro h
    refine (range_ideleClassNorm_le_range_iff L (hilbertClassField K Ω)).1 ?_
    rw [range_ideleClassNorm_hilbertClassField]
    rintro _ ⟨x, hx, rfl⟩
    rw [← ker_reciprocityMap, MonoidHom.mem_ker, reciprocityMap_mk]
    refine ideleSymbol_eq_one_of_isUnramifiedEverywhere K L h fun v ↦ ?_
    have hx' : x ∈ (Modulus.one : Modulus K).congruenceSubgroup := by
      rw [Modulus.congruenceSubgroup_one]
      exact hx
    have hv := ((Modulus.one : Modulus K).mem_congruenceSubgroup.1 hx').1 v
    rw [(Modulus.exponent_eq_zero_iff _ v).2 (Modulus.not_dvd_one_ideal v)] at hv
    exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.2
      (mem_unitsLevel.1 hv).1
end GroundTheory.Global
