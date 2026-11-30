-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.constantTerm_eq_setIntegral_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:43:18.985141+00:00
-- url     : https://prove2.me/submissions/af97dcce-28c7-4261-b649-681ff4170365

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Theorems.hex_52.hex_8c.Thm_GroundTheory_Automorphic_GL2Classical_unipAdele_add
import Theorems.hex_c5.hex_86.Thm_GroundTheory_Automorphic_GL2Classical_unipAdele_algebraMap
import Theorems.hex_a8.hex_5b.Thm_GroundTheory_Automorphic_GL2Classical_constantTerm_eq_setIntegral_fundamentalSet
import Theorems.hex_44.hex_d0.Thm_GroundTheory_Global_isAddFundamentalDomain_fundamentalSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsLeftInvariant φ)
    {D : Set 𝔸[ℚ]}
    (hD : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 ℚ) ℚ) D (adeleMeasure ℚ))
    (g : AdelicGL ℚ 2) :
    constantTerm 1 φ g = ∫ x in D, φ (unipAdele x * g) ∂adeleMeasure ℚ := by
  rw [constantTerm_eq_setIntegral_fundamentalSet]
  refine (isAddFundamentalDomain_fundamentalSet ℚ).setIntegral_eq hD fun ξ x => ?_
  obtain ⟨_, q, rfl⟩ := ξ
  change φ (unipAdele (algebraMap ℚ 𝔸[ℚ] q + x) * g) = _
  rw [unipAdele_add, unipAdele_algebraMap, mul_assoc, hφ]
end GroundTheory.Automorphic.GL2Classical
