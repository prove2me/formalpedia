-- Prove2me | solution 1 for CompanionTheory.Rg.FlSep.mem_orbit_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:16:43.00702+00:00
-- url     : https://prove2.me/submissions/68d7206d-cca8-4150-a6d8-3ca4ecaca7af

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_3e.hex_b2.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_DenseRangeOfNotIsReal
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7d.hex_a2.Def_Formalism_LocalToGlobal_IndefiniteReal_CoreTExist
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_a2.hex_50.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_StabOfMemLevelOpen
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped TensorProduct Matrix Pointwise
noncomputable section
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.FlSep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace CompanionTheory.Rg.FlSep
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {K : Subgroup (GLoc σ J v)} {W : Subgroup (GAd σ J)}
    (hW : W ≤ K.comap (proj σ J v)) {g g' : GLoc σ J v} {γ γ' : GRat σ J} {a w w' : GAd σ J} (hw : w ∈ W)
    (hw' : w' ∈ W) (e : emb σ J v g = ratEmb σ J γ * a * w) (e' : emb σ J v g' = ratEmb σ J γ' * a * w') :
    ∃ x ∈ ratGroup σ J v W, ∃ k ∈ K, x * g = g' * k := by
  have e1 : ratEmb σ J (γ' * γ⁻¹) = emb σ J v g' * (w'⁻¹ * w) * (emb σ J v g)⁻¹ := by
    rw [e, e', map_mul, map_inv]; group
  have hm : ratEmb σ J (γ' * γ⁻¹) ∈ (emb σ J v).range ⊔ W := by
    rw [e1]
    exact mul_mem (mul_mem (Subgroup.mem_sup_left ⟨g', rfl⟩)
      (Subgroup.mem_sup_right (mul_mem (inv_mem hw') hw))) (inv_mem (Subgroup.mem_sup_left ⟨g, rfl⟩))
  refine ⟨_, ⟨_, hm, rfl⟩, proj σ J v (w'⁻¹ * w), hW (mul_mem (inv_mem hw') hw), ?_⟩
  have e2 : ratLoc σ J v (γ' * γ⁻¹) = g' * proj σ J v (w'⁻¹ * w) * g⁻¹ := by
    rw [← proj_ratEmb, e1, map_mul, map_mul, map_inv, proj_emb_self, proj_emb_self]
  rw [e2]
  group
end CompanionTheory.Rg.FlSep
