-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.hasCentralChar_parabolicInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:33:11.00217+00:00
-- url     : https://prove2.me/submissions/e0075b63-8394-482c-b803-a227b304d258

import Mathlib
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Theorems.hex_d8.hex_45.Thm_GroundTheory_Automorphic_Parabolic_sqrtModular_of_mem_center
import Theorems.hex_7f.hex_61.Thm_GroundTheory_Automorphic_Parabolic_leviProj_of_mem_levi
import Theorems.hex_7b.hex_cf.Thm_GroundTheory_Automorphic_Parabolic_mem_parabolicIndSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {α : Type*} [LinearOrder α] {β : Fin n → α}
    {W : Type*} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ (levi F n β) W}
    {ω : GL (Fin n) F → ℂ}
    (hτ : ∀ z (hz : z ∈ Subgroup.center (GL (Fin n) F)), ∀ w,
      τ ⟨z, center_le_levi β hz⟩ w = ω z • w) :
    HasCentralChar (parabolicInd F n β τ) ω := by
  intro z hz f
  apply Subtype.ext
  funext x
  have hf := ((mem_parabolicIndSpace τ).1 f.2).1 ⟨z, levi_le_blockUpper (center_le_levi β hz)⟩ x
  change (f : GL (Fin n) F → W) (x * z) = ω z • (f : GL (Fin n) F → W) x
  rw [Subgroup.mem_center_iff.1 hz x]
  change (f : GL (Fin n) F → W) (z * x) = _ at hf
  rw [hf, sqrtModular_of_mem_center hz, one_smul, leviProj_of_mem_levi (center_le_levi β hz),
    hτ z hz]
end GroundTheory.Automorphic.Parabolic
