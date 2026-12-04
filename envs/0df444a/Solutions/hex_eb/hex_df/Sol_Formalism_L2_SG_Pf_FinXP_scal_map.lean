-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.scal_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:20:44.408895+00:00
-- url     : https://prove2.me/submissions/0e66bb84-7005-4a1a-9a70-42880e40f632

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_03.hex_07.Thm_P2M_Formalism_L2_SG_Pf_FinXP_mem_gmap_iff__507c58134878
import Theorems.hex_87.hex_c0.Thm_Formalism_L2_SG_Pf_FinXP_mapL_inv_mapL
import Theorems.hex_d4.hex_10.Thm_Formalism_L2_SG_Pf_FinXP_scal_map_fwd
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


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
    IsScalar (Formalism.HermitianLatticesTheory.gmap δ Λ) (Formalism.L2.SG.Saturated.mapL δ hδ F) (Formalism.L2.SG.Saturated.mapL δ hδ F')
      (Formalism.L2.SG.Saturated.mapL δ hδ F'') (δ * B * δ⁻¹) ↔ IsScalar Λ F F' F'' B := by

  constructor
  · intro h
    have hδi : δ⁻¹ ∈ Formalism.HermitianLatticesTheory.isom S.hT := Subgroup.inv_mem _ hδ
    have h2 := scal_map_fwd δ⁻¹ (δ * B * δ⁻¹) hδi h
    have hg : Formalism.HermitianLatticesTheory.gmap δ⁻¹ (Formalism.HermitianLatticesTheory.gmap δ Λ) = Λ := by
      ext x
      rw [mem_gmap_iff', mem_gmap_iff']
      show δ.symm (δ x) ∈ Λ ↔ x ∈ Λ
      rw [LinearEquiv.symm_apply_apply]
    have hb : δ⁻¹ * (δ * B * δ⁻¹) * δ⁻¹⁻¹ = B := by group
    rw [hg, hb, mapL_inv_mapL, mapL_inv_mapL, mapL_inv_mapL] at h2
    exact h2
  · exact scal_map_fwd δ B hδ
end Formalism.L2.SG.Pf.FinXP
