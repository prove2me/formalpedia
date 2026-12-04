-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.scal_map_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:18:47.416694+00:00
-- url     : https://prove2.me/submissions/011c4841-6047-426d-8269-e7301b16e266

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_fe.hex_fe.Thm_Formalism_L2_SG_Pf_FinXP_sg_map
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_3a.hex_90.Thm_Formalism_L2_SG_Pf_AtPt_sg_map
import Theorems.hex_c5.hex_4a.Thm_Formalism_L2_SG_Pf_FinXP_mem_map_iff
import Theorems.hex_e3.hex_23.Thm_Formalism_L2_SG_Pf_FinXP_orth_pull
import Theorems.hex_e9.hex_a9.Thm_Formalism_L2_SG_Pf_FinXP_xplus_frame
import Theorems.hex_93.hex_7c.Thm_Formalism_L2_SG_Pf_UUE_mapL
import Theorems.hex_a9.hex_db.Thm_Formalism_L2_SG_Pf_Xsp_mapL
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f1.hex_ef.Thm_P2M_Formalism_L2_SG_Pf_frame_mapL__5c561a98596d
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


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
    (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hS : IsScalar Λ F F' F'' B) :
    IsScalar (Formalism.HermitianLatticesTheory.gmap δ Λ) (Formalism.L2.SG.Saturated.mapL δ hδ F) (Formalism.L2.SG.Saturated.mapL δ hδ F')
      (Formalism.L2.SG.Saturated.mapL δ hδ F'') (δ * B * δ⁻¹) := by
  have hfr : ∀ {T₀ : E} (G : LFlag S r T₀), ∀ a, frame (Formalism.L2.SG.Saturated.mapL δ hδ G) a = δ (frame G a) :=
    fun G a => congrFun (frame_mapL' δ hδ G) a
  have hY : ∀ G : LFlag S r T', ∀ {y : S.V},
      y ∈ Ylift (Formalism.HermitianLatticesTheory.gmap δ Λ) (Formalism.L2.SG.Saturated.mapL δ hδ F) (Formalism.L2.SG.Saturated.mapL δ hδ G) →
      δ.symm y ∈ Ylift Λ F G := by
    intro G y hy
    refine ⟨?_, ?_⟩
    · have := hy.1; rw [UUE_mapL δ hδ] at this; exact (mem_map_iff δ _ _).1 this
    · exact orth_pull hδ _ (fun w hw => xplus_frame (hfr F) hw) hy.2
  have hY' : ∀ G : LFlag S r T', ∀ {y : S.V},
      y ∈ Ylift' (Formalism.HermitianLatticesTheory.gmap δ Λ) (Formalism.L2.SG.Saturated.mapL δ hδ F) (Formalism.L2.SG.Saturated.mapL δ hδ G) →
      δ.symm y ∈ Ylift' Λ F G := by
    intro G y hy
    refine ⟨?_, ?_⟩
    · have := hy.1; rw [UUE_mapL δ hδ] at this; exact (mem_map_iff δ _ _).1 this
    · exact orth_pull hδ _ (fun w hw => xplus_frame (hfr G) hw) hy.2
  intro y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' h12 h2'' al al'
  have c12 : δ.symm y1 - δ.symm y2 ∈ Xsp F := by
    rw [Xsp_mapL δ hδ, mem_map_iff, map_sub] at h12; exact h12
  have c2 : δ.symm y2'' - B (δ.symm y1') ∈ Xsp F'' := by
    rw [Xsp_mapL δ hδ, mem_map_iff, map_sub] at h2''
    have e : δ.symm ((δ * B * δ⁻¹) y1') = B (δ.symm y1') := by
      show δ.symm (δ (B (δ.symm y1'))) = _; rw [δ.symm_apply_apply]
    rwa [e] at h2''
  have key := hS _ (hY F' hy1) _ (hY F'' hy2) _ (hY' F' hy1') _ (hY' F'' hy2'') c12 c2 al al'
  rw [sg_map δ hδ, sg_map δ hδ]; exact key
end Formalism.L2.SG.Pf.FinXP
