-- Prove2me | solution 1 for GroundTheory.LocalField.directed_isUnramifiedSubextension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T08:54:12.941422+00:00
-- url     : https://prove2.me/submissions/4fda71c4-cfb2-45ea-957a-4b9bb13fc846

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_26.Def_GroundTheory_LocalFields_UnramifiedRootsOfUnity
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_e8.hex_d0.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ProfiniteInteger
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_26.hex_0b.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Frobenius
import Definitions.hex_18.hex_7a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Valuation
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Theorems.hex_de.hex_df.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_le_adjoin
import Theorems.hex_28.hex_7b.Thm_GroundTheory_LocalField_isUnramifiedSubextension_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel IntermediateField GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω]
variable [HasUnramifiedRoots K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution :
    Directed (· ≤ ·) (fun E : {E : IntermediateField K Ω // IsUnramifiedSubextension E} ↦ E.1) := by
  rintro ⟨E₁, h₁⟩ ⟨E₂, h₂⟩
  have := h₁.1
  have := h₂.1
  have hn : Module.finrank K E₁ * Module.finrank K E₂ ≠ 0 :=
    mul_ne_zero Module.finrank_pos.ne' Module.finrank_pos.ne'
  obtain ⟨ζ, hζ⟩ := HasUnramifiedRoots.exists_isPrimitiveRoot (K := K) (Ω := Ω) _ hn
  exact ⟨⟨K⟮ζ⟯, (isUnramifiedSubextension_adjoin hn hζ).1⟩,
    h₁.le_adjoin hn (dvd_mul_right _ _) hζ, h₂.le_adjoin hn (dvd_mul_left _ _) hζ⟩
end GroundTheory.LocalField
