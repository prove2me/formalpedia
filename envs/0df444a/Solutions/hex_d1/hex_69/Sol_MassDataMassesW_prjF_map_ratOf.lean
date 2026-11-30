-- Prove2me | solution 1 for MassDataMassesW.prjF_map_ratOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:28:10.344845+00:00
-- url     : https://prove2.me/submissions/02430652-a602-46fa-8732-5bf7da60621b

import Mathlib
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Theorems.hex_e5.hex_fd.Thm_MassDataMassesW_inj_Af
import Theorems.hex_e7.hex_2d.Thm_MassDataMassesW_inclR_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
namespace MassDataMassesW
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
private theorem actTup_bc (R : Type) [CommRing R] [Algebra F R] (u : GL (Fin n) E) {a : ℕ}
    (X : Fin a → Fin n → E) :
    actTup R (Formalism.UG.bc (inclR (F := F) (E := E) R) u) (ratTup (F := F) R X) =
      ratTup (F := F) R (fun b => (u : Matrix (Fin n) (Fin n) E).mulVec (X b)) := by
  funext b i
  first
  | simp [actTup, ratTup, Formalism.UG.bc, Matrix.mulVec, dotProduct, map_sum]
  | simp [actTup, ratTup, Formalism.UG.bc, Matrix.mulVec, Matrix.dotProduct, map_sum]
variable [FiniteDimensional F E]
end Gen
end MassDataMassesW
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
open MassDataMassesW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
namespace MassDataMassesW
theorem _root_.solution :
    (ratOf (K := Hsub (AF F) σ J P)).map (prjF σ J P) =
      (HFinIn (Af F) σ J : Subgroup (HA (Af F) σ J)).subgroupOf (Hsub (Af F) σ J P) := by
  ext δ
  constructor
  · intro hδ
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hδ
    have hmem : HA.mat (AF F) σ J (γ : HA (AF F) σ J) ∈ HFin (AF F) σ J := hγ
    obtain ⟨u, hu, hγu⟩ := Subgroup.mem_map.mp hmem
    show HA.mat (Af F) σ J (prjF σ J P γ : HA (Af F) σ J) ∈ HFin (Af F) σ J
    refine Subgroup.mem_map.mpr ⟨u, hu, ?_⟩
    show Formalism.UG.bc (inclR (F := F) (E := E) (Af F)) u =
      Formalism.UG.bc (tensMap (E := E) (sndA F)) (HA.mat (AF F) σ J (γ : HA (AF F) σ J))
    rw [← hγu]
    ext i j
    simp [Formalism.UG.bc, tensMap_inclR]
  · intro hδ
    have hmem : HA.mat (Af F) σ J (δ : HA (Af F) σ J) ∈ HFin (Af F) σ J := hδ
    obtain ⟨u, hu, hδu⟩ := Subgroup.mem_map.mp hmem
    have hcomm : (inclR (F := F) (E := E) (AF F)).comp (σ : E →+* E) =
        (sigR (AF F) σ).comp (inclR (F := F) (E := E) (AF F)) := by
      ext e
      simp [inclR, sigR]
    have hHR : Formalism.UG.bc (inclR (F := F) (E := E) (AF F)) u ∈ HR (AF F) σ J :=
      Formalism.UG.P.bc_mem _ _ _ hcomm J u hu
    let g : HA (AF F) σ J := ⟨_, hHR⟩
    have hX : (fun b => (u : Matrix (Fin n) (Fin n) E).mulVec (tupH P b)) = tupH P := by
      have hst : actTup (Af F) (HA.mat (Af F) σ J (δ : HA (Af F) σ J))
          (ratTup (F := F) (Af F) (tupH P)) = ratTup (F := F) (Af F) (tupH P) := δ.2
      rw [← hδu, actTup_bc] at hst
      funext b i
      have := congrFun (congrFun hst b) i
      first
      | exact inclR_injective (E := E) (Af F) (inj_Af F) this
      | exact inclR_injective (E := E) (Af F) (inj_Af F) (by simpa [ratTup] using this)
    have hg : g ∈ Hsub (AF F) σ J P := by
      show actTup (AF F) (Formalism.UG.bc (inclR (F := F) (E := E) (AF F)) u)
        (ratTup (F := F) (AF F) (tupH P)) = ratTup (F := F) (AF F) (tupH P)
      rw [actTup_bc, hX]
    refine Subgroup.mem_map.mpr ⟨⟨g, hg⟩, ?_, ?_⟩
    · show HA.mat (AF F) σ J g ∈ HFin (AF F) σ J
      exact Subgroup.mem_map.mpr ⟨u, hu, rfl⟩
    · apply Subtype.ext
      apply Subtype.ext
      show Formalism.UG.bc (tensMap (E := E) (sndA F)) (Formalism.UG.bc (inclR (F := F) (E := E) (AF F)) u) =
        HA.mat (Af F) σ J (δ : HA (Af F) σ J)
      rw [← hδu]
      ext i j
      simp [Formalism.UG.bc, tensMap_inclR]
end MassDataMassesW
