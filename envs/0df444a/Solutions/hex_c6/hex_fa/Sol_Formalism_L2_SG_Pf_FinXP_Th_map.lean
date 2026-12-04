-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.Th_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:18:00.875258+00:00
-- url     : https://prove2.me/submissions/fd97eb2f-3c3b-49e0-a1eb-70ef9cdea8cd

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_d7.hex_70.Thm_Formalism_L2_SG_Pf_FinXP_mem_Th
import Theorems.hex_45.hex_78.Thm_Formalism_L2_SG_Pf_FinXP_mem_ThPairs
import Theorems.hex_c5.hex_4a.Thm_Formalism_L2_SG_Pf_FinXP_mem_map_iff
import Theorems.hex_93.hex_7c.Thm_Formalism_L2_SG_Pf_UUE_mapL
import Theorems.hex_a9.hex_db.Thm_Formalism_L2_SG_Pf_Xsp_mapL
import Theorems.hex_82.hex_72.Thm_Formalism_L2_SG_Pf_orth_map_sat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_b8.hex_59.Thm_PI_ScalarPairDr_W_mem_ThPairs
import Theorems.hex_f6.hex_4b.Thm_PI_UnitaryGroupMassFormula_BetaIndep_mem_ThPairs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {F' F'' : LFlag S r T'} (δ B : S.V ≃ₗ[E] S.V)
    (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT) :
    Th (Formalism.HermitianLatticesTheory.gmap δ Λ) (Formalism.L2.SG.Saturated.mapL δ hδ F) (Formalism.L2.SG.Saturated.mapL δ hδ F')
      (Formalism.L2.SG.Saturated.mapL δ hδ F'') (δ * B * δ⁻¹) = (Th Λ F F' F'' B).map (δ : S.V →ₗ[E] S.V) := by
  have hH : ∀ G : LFlag S r T', Hp (Formalism.HermitianLatticesTheory.gmap δ Λ) (Formalism.L2.SG.Saturated.mapL δ hδ F)
      (Formalism.L2.SG.Saturated.mapL δ hδ G) = (Hp Λ F G).map (δ : S.V →ₗ[E] S.V) := fun G => by
    unfold Hp
    rw [UUE_mapL δ hδ Λ F G, orth_map_sat δ hδ]
  have happ : ∀ x, (δ * B * δ⁻¹) (δ x) = δ (B x) := fun x => by
    show δ (B (δ.symm (δ x))) = _; rw [δ.symm_apply_apply]
  ext y
  rw [mem_Th, Submodule.mem_map]
  constructor
  · rintro ⟨y₂, hp⟩
    rw [mem_ThPairs, hH, hH, Xsp_mapL δ hδ, Xsp_mapL δ hδ, mem_map_iff, mem_map_iff, mem_map_iff, mem_map_iff] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨δ.symm y, ?_, δ.apply_symm_apply y⟩
    rw [mem_Th]
    refine ⟨δ.symm y₂, ?_⟩
    rw [mem_ThPairs]
    refine ⟨h1, h2, by rwa [map_sub] at h3, ?_⟩
    have e : δ.symm ((δ * B * δ⁻¹) y - y₂) = B (δ.symm y) - δ.symm y₂ := by
      rw [map_sub]; show δ.symm (δ (B (δ.symm y))) - _ = _; rw [δ.symm_apply_apply]
    rwa [e] at h4
  · rintro ⟨x, hx, rfl⟩
    rw [mem_Th] at hx
    obtain ⟨x₂, hp⟩ := hx
    rw [mem_ThPairs] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨δ x₂, ?_⟩
    rw [mem_ThPairs, hH, hH, Xsp_mapL δ hδ, Xsp_mapL δ hδ]
    refine ⟨Submodule.mem_map_of_mem h1, Submodule.mem_map_of_mem h2, ?_, ?_⟩
    · show δ x - δ x₂ ∈ _
      rw [← map_sub]; exact Submodule.mem_map_of_mem h3
    · show (δ * B * δ⁻¹) (δ x) - δ x₂ ∈ _
      rw [happ, ← map_sub]; exact Submodule.mem_map_of_mem h4
end Formalism.L2.SG.Pf.FinXP
