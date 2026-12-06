-- Prove2me | solution 1 for GlobalTheory.T.rowLattice_automorphisms_eq_adapted_mod_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:03:52.518714+00:00
-- url     : https://prove2.me/submissions/c282516c-694d-4b3d-8bc5-09ec65a65667

import Mathlib
import Definitions.hex_09.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeAutomorphismsEqAdaptedModUnipotent
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_44.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeAutomorphismsEqAdaptedModUnipotentStatement
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_AutQuot_NU_coe
import Theorems.hex_06.hex_81.Thm_GlobalTheory_AutQuot_NU_conj
import Theorems.hex_68.hex_36.Thm_GlobalTheory_AutQuot_NU_subgroupOf
import Theorems.hex_df.hex_00.Thm_GlobalTheory_AutQuot_X_le_perp
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_AutQuot_frameAdaptedIsometry_vector_sub_mem_flag
import Theorems.hex_70.hex_01.Thm_GlobalTheory_AutQuot_frame_last
import Theorems.hex_bd.hex_e4.Thm_GlobalTheory_AutQuot_ind_apply_mk
import Theorems.hex_69.hex_61.Thm_GlobalTheory_AutQuot_map_eq_of_mapsTo
import Theorems.hex_46.hex_3d.Thm_GlobalTheory_AutQuot_mem_NLam_iff
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_AutQuot_mk_eq_iff
import Theorems.hex_78.hex_2e.Thm_GlobalTheory_AutQuot_orth_eq
import Theorems.hex_8b.hex_b0.Thm_GlobalTheory_AutQuot_stab_mapsP
import Theorems.hex_22.hex_1e.Thm_GlobalTheory_AutQuot_stab_mapsX
import Theorems.hex_ce.hex_ed.Thm_GlobalTheory_AutQuot_z_perp
import Theorems.hex_8f.hex_3f.Thm_GlobalTheory_EichlerUnip_eichler_mem_unipotent
import Theorems.hex_81.hex_c4.Thm_GlobalTheory_LoopC_FunIdx_exists_dual_vec
import Theorems.hex_a2.hex_c2.Thm_GlobalTheory_NonzeroIntegerSmulMem_exists_ne_zero_smul_mem
import Theorems.hex_4d.hex_67.Thm_GlobalTheory_RowPartner_X_le_orth
import Theorems.hex_74.hex_4c.Thm_GlobalTheory_RowPartner_mem_orth_iff
import Theorems.hex_e4.hex_fc.Thm_GlobalTheory_RowPartner_z_mem_orth
import Theorems.hex_d8.hex_dd.Thm_GlobalTheory_RowPartner_z_not_mem_X
import Theorems.hex_d1.hex_2f.Thm_GlobalTheory_SameInner_G_X
import Theorems.hex_1a.hex_2b.Thm_GlobalTheory_SameInner_G_e
import Theorems.hex_63.hex_ee.Thm_GlobalTheory_SameInner_G_f
import Theorems.hex_d3.hex_ae.Thm_GlobalTheory_SameInner_G_inj
import Theorems.hex_b2.hex_7a.Thm_GlobalTheory_SameInner_G_isom
import Theorems.hex_c8.hex_ff.Thm_GlobalTheory_SameInner_G_perp
import Theorems.hex_c0.hex_e2.Thm_GlobalTheory_SameInner_G_w
import Theorems.hex_db.hex_72.Thm_GlobalTheory_SameInner_Xa_le_X
import Theorems.hex_e0.hex_ea.Thm_GlobalTheory_SameInner_isSplitRow_of_rowLat
import Theorems.hex_86.hex_a7.Thm_GlobalTheory_SameInner_map_latSpan
import Theorems.hex_8b.hex_37.Thm_GlobalTheory_SameInner_mem_Lsub
import Theorems.hex_34.hex_2a.Thm_GlobalTheory_SameInner_of_mem_Lsub
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_SameInner_perpX
import Theorems.hex_c2.hex_bc.Thm_GlobalTheory_SameInner_perp_iff
import Theorems.hex_03.hex_e3.Thm_GlobalTheory_SameInner_pr_of_perp
import Theorems.hex_18.hex_b0.Thm_GlobalTheory_SameInner_pr_spanE
import Theorems.hex_4c.hex_74.Thm_GlobalTheory_SameInner_sig_X
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_SameInner_sig_Xa
import Theorems.hex_f9.hex_e1.Thm_GlobalTheory_SameInner_sig_perp
import Theorems.hex_b9.hex_d3.Thm_GlobalTheory_SameInner_sig_step
import Theorems.hex_95.hex_69.Thm_GlobalTheory_SameInner_split_perp
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_SameInner_symm_mem
import Theorems.hex_9c.hex_af.Thm_GlobalTheory_T_exists_isometry_unitriangularizing_flag_stabilizer
import Theorems.hex_d5.hex_ed.Thm_GlobalTheory_Unfold_Model_gmap_mul
import Theorems.hex_02.hex_92.Thm_GlobalTheory_Unfold_Model_mem_gmap
import Theorems.hex_55.hex_9e.Thm_P2M_Formalism_MainNotions_BridgeLemma__Lsub_gmap_of_isometry_08ae8753fc0b
import Theorems.hex_12.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_Lsub_ae1cb0afefe2
import Theorems.hex_bf.hex_be.Thm_P2M_GlobalTheory_AutQuot_toFun__inj_a4a5140ceefc
import Theorems.hex_a6.hex_cb.Thm_automorphism_lattice_finite
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end GlobalTheory.AutQuot
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowPartner
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
theorem exists_smul_mem_lat (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L) (x : S.V) :
    ∃ r : 𝓞 E, r ≠ 0 ∧ r • x ∈ L := by
  first
  | exact @_root_.GlobalTheory.NonzeroIntegerSmulMem.exists_ne_zero_smul_mem
  | exact _root_.GlobalTheory.NonzeroIntegerSmulMem.exists_ne_zero_smul_mem
  | (apply _root_.GlobalTheory.NonzeroIntegerSmulMem.exists_ne_zero_smul_mem <;> assumption)
  | (intros; apply _root_.GlobalTheory.NonzeroIntegerSmulMem.exists_ne_zero_smul_mem <;> assumption)
  | (intros; apply @_root_.GlobalTheory.NonzeroIntegerSmulMem.exists_ne_zero_smul_mem <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.NonzeroIntegerSmulMem.exists_ne_zero_smul_mem ..)
end Gen
end GlobalTheory.RowPartner
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowPartner
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
theorem exists_partner_rep (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T)
    (hlat : Submodule.IsLattice E Λ) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hz : F.fl.z ∈ Λ)
    (hprim : ∀ c : E, c • F.fl.z ∈ Lsub Λ F → ∃ o : 𝓞 E, (o : E) = c) :
    ∃ σ ∈ Lrep Λ F, S.hT σ F.fl.z = 1 := by
  have hzX := z_not_mem_X Λ F hprim
  obtain ⟨φ, hφX, hφz⟩ := LinearMap.exists_extend_of_notMem (0 : Xsp F →ₗ[E] E) hzX 1
  have hφ0 : ∀ y ∈ Xsp F, φ y = 0 := fun y hy => by simpa using congr($hφX ⟨y, hy⟩)
  set U : Submodule E S.V := Xsp F ⊔ Submodule.span E {F.fl.z} with hUdef
  set M0 : Submodule (𝓞 E) S.V := Λ ⊓ toO S U with hM0
  have hUo : U ≤ orth S (Xsp F) := sup_le (X_le_orth F)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (z_mem_orth F))
  have hprimM : IsPrimitiveSub M0 Λ := by
    refine ⟨inf_le_left, le_antisymm (le_inf inf_le_left fun x hx => Submodule.subset_span hx) ?_⟩
    refine inf_le_inf_left _ ?_
    intro x hx
    exact (Submodule.span_le (p := U)).2 (fun y hy => hy.2) hx
  have hint : ∀ x : M0, ∃ o : 𝓞 E, (o : E) = φ x := by
    rintro ⟨x, hxΛ, hxU⟩
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 (show x ∈ U from hxU)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hxo : y + a • F.fl.z ∈ orth S (Xsp F) := hUo hxU
    obtain ⟨o, ho⟩ := hprim a ⟨by
        have h1 : y + a • F.fl.z ∈ Lrep Λ F := ⟨hxΛ, hxo⟩
        have h2 : -y ∈ toO S (Xsp F) := (Xsp F).neg_mem hy
        have := Submodule.add_mem_sup h1 h2
        simpa using this, (orth S (Xsp F)).smul_mem a (z_mem_orth F)⟩
    refine ⟨o, ?_⟩
    simp [map_add, hφ0 y hy, hφz, ho]
  choose ψ hψ using hint
  let ψ' : M0 →ₗ[𝓞 E] 𝓞 E :=
    { toFun := ψ
      map_add' := fun x y => by
        apply RingOfIntegers.ext
        simp [hψ]
      map_smul' := fun c x => by
        apply RingOfIntegers.ext
        simp only [hψ, RingHom.id_apply, smul_eq_mul, map_mul, Submodule.coe_smul]
        rw [← algebraMap_smul E c (x : S.V), map_smul]
        simp [hψ] }
  obtain ⟨w, hw⟩ := GlobalTheory.LoopC.FunIdx.exists_dual_vec S M0 Λ hlat hprimM ψ'
  have hwM : ∀ x (hx : x ∈ M0), S.hT w x = φ x := fun x hx => by
    rw [← hw ⟨x, hx⟩]; exact hψ ⟨x, hx⟩
  have hwΛ : (w : S.V) ∈ Λ := by
    have := w.2.1
    rwa [hU] at this
  refine ⟨w, ⟨hwΛ, ?_⟩, ?_⟩
  · show (w : S.V) ∈ orth S (Xsp F)
    rw [mem_orth_iff]
    intro x hx
    obtain ⟨c, hc0, hcx⟩ := exists_smul_mem_lat Λ hlat x
    have hcX : c • x ∈ Xsp F := by
      rw [← algebraMap_smul E c x]; exact (Xsp F).smul_mem _ hx
    have hm : c • x ∈ M0 := ⟨hcx, Submodule.mem_sup_left hcX⟩
    have h1 := hwM _ hm
    rw [hφ0 _ hcX] at h1
    have h2 : S.hT w x = 0 := by
      rw [← algebraMap_smul E c x, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by simpa using hc0)
    rw [← S.herm.eq, h2]; simp
  · rw [hwM _ ⟨hz, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩, hφz]
end Gen
end GlobalTheory.RowPartner
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowPartner
theorem exists_partner_rowLat : ∀ (D : D7) (T : D.host.E) (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D),
    IsRowLat D F0 Λ → ∃ σ ∈ Lrep Λ (lf D F0), (VS D).hT σ F0.z = 1 := by
  intro D T F0 Λ h
  obtain ⟨_, ⟨hlat, hU, ⟨hz, _⟩, ⟨_, hprim⟩⟩, _⟩ := h
  exact exists_partner_rep Λ (lf D F0) hlat hU hz hprim
end GlobalTheory.RowPartner
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_lattice_representative_normalised : ∀ (D : D7) (T : D.host.E) (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D), IsRowLat D F0 Λ → ∃ σ ∈ Lrep Λ (lf D F0), (VS D).hT σ F0.z = 1 := by
  first | exact @GlobalTheory.RowPartner.exists_partner_rowLat | exact GlobalTheory.RowPartner.exists_partner_rowLat | (intros; apply GlobalTheory.RowPartner.exists_partner_rowLat <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
theorem lift_fix (hΛ : IsRowLat D F0 Λ) {a : GV D} (ha : a ∈ A0 F0 Λ) :
    ∃ γ ∈ stabF D F0, Formalism.HermitianLatticesTheory.gmap γ Λ = Λ ∧ ∀ y ∈ perpS (VS D) F0.X, γ y - a y ∈ F0.X := by
  obtain ⟨σ, hσ, hσz⟩ := GlobalTheory.T.exists_lattice_representative_normalised D T F0 Λ hΛ
  obtain ⟨-, ⟨-, hU, ⟨hzΛ, -⟩, -⟩, -⟩ := hΛ
  have hzΛ' : F0.z ∈ Λ := hzΛ
  have hx0X : a F0.z - F0.z ∈ F0.X := frameAdaptedIsometry_vector_sub_mem_flag F0 ha.1
  have haz : a F0.z ∈ Λ := by
    have : a F0.z ∈ Formalism.HermitianLatticesTheory.gmap a Λ := ⟨F0.z, hzΛ', rfl⟩
    rwa [ha.2] at this
  have hx0L : a F0.z - F0.z ∈ XLam Λ (lf D F0) := ⟨Λ.sub_mem haz hzΛ', hx0X⟩
  obtain ⟨n, hn, t, hnX, hnf⟩ :=
    GlobalTheory.EichlerUnip.eichler_mem_unipotent D T (lf D F0) Λ hU σ hσ (a F0.z - F0.z) hx0L
  have hx0z : (hS D).hT (a F0.z - F0.z) F0.z = 0 := z_perp F0 _ hx0X
  have hσz' : (hS D).hT σ F0.z = 1 := hσz
  have hnz : n (a F0.z) = F0.z := by
    have e : a F0.z = F0.z + (a F0.z - F0.z) := by abel
    rw [e, map_add, hnX _ hx0X, hnf F0.z, hσz', hx0z]
    simp
  have hnA := (mem_NLam_iff F0 Λ n).1 hn
  refine ⟨n * a, ⟨Subgroup.mul_mem _ hnA.1.1.1 ha.1.1, fun j => ?_, by rw [mul_apply', hnz]⟩, ?_, ?_⟩
  · exact map_eq_of_mapsTo _ _ fun x hx => adapt_mapsTo F0 hnA.1.1 j _ (adapt_mapsTo F0 ha.1 j x hx)
  · rw [GlobalTheory.Unfold.Model.gmap_mul, ha.2, hnA.1.2]
  · intro y hy
    exact hnA.2 _ (adaptedLatticeAutomorphism_mapsTo_perp ha y hy)
end GlobalTheory.AutQuot
end
end
section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SameInner
section Gen4
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E} (F0 : FlagG S r T)
open Formalism.L2.SG.Saturated
theorem map_G_eq {aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E} {Λa Λb La Lb : Submodule (𝓞 E) S.V}
    {fa fb : Fin r → S.V} (ha : DualFr F0.e fa) (hb : DualFr F0.e fb)
    (hLa : ∀ x ∈ La, ∀ a, S.hT (F0.e a) x = 0 ∧ S.hT (fa a) x = 0)
    (hLb : ∀ x ∈ Lb, ∀ a, S.hT (F0.e a) x = 0 ∧ S.hT (fb a) x = 0)
    (hΛa : Λa = latSpan aa F0.e ⊔ La ⊔ latSpan (fun a => (aa a)⁻¹) fa)
    (hΛb : Λb = latSpan aa F0.e ⊔ Lb ⊔ latSpan (fun a => (aa a)⁻¹) fb)
    (σ : S.V ≃ₗ[E] S.V) (hσ : ∀ x y, S.hT (σ x) (σ y) = S.hT x y)
    (hσX : ∀ x ∈ Submodule.span E (Set.range F0.e), σ x ∈ Submodule.span E (Set.range F0.e))
    (hσX' : ∀ x ∈ Submodule.span E (Set.range F0.e), σ.symm x ∈ Submodule.span E (Set.range F0.e))
    (hL : Lsub (Formalism.HermitianLatticesTheory.gmap σ Λa) (⟨F0, F0.z⟩ : LFlag S r T) = Lsub Λb ⟨F0, F0.z⟩) :
    Λa.map ((G F0.e fa fb σ).restrictScalars (𝓞 E)) = Λb := by
  have hA : ∀ l ∈ La, G F0.e fa fb σ l ∈ Lb := by
    intro l hl
    have hle : ∀ a, S.hT (F0.e a) l = 0 := fun a => (hLa l hl a).1
    have hσl : σ l ∈ Formalism.HermitianLatticesTheory.gmap σ Λa := by
      refine Submodule.mem_map_of_mem (f := ((σ : S.V →ₗ[E] S.V).restrictScalars (𝓞 E))) ?_
      rw [hΛa]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hl)
    have hp := sig_perp σ hσ hσX' hle
    have h1 := mem_Lsub F0 hσl hp
    rw [hL] at h1
    obtain ⟨m, hm, hmp, hmx⟩ := of_mem_Lsub F0 h1
    obtain ⟨s, hs, l', hl', rfl⟩ := split_perp F0 hb hLb hΛb hm hmp
    have e1 : σ l = l' + ((σ l - (s + l')) + s) := by abel
    rw [G_w σ hle (fun a => (hLa l hl a).2)]
    try simp only [LinearEquiv.coe_coe]
    rw [e1, map_add, pr_spanE hb (Submodule.add_mem _ hmx hs), add_zero,
      pr_of_perp l' (fun a => (hLb l' hl' a).1) (fun a => (hLb l' hl' a).2)]
    exact hl'
  have hB : ∀ l' ∈ Lb, ∃ l ∈ La, G F0.e fa fb σ l = l' := by
    intro l' hl'
    have hle' : ∀ a, S.hT (F0.e a) l' = 0 := fun a => (hLb l' hl' a).1
    have hl'Λ : l' ∈ Λb := by rw [hΛb]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hl')
    have h1 := mem_Lsub F0 hl'Λ hle'
    rw [← hL] at h1
    obtain ⟨m, hm, hmp, hmx⟩ := of_mem_Lsub F0 h1
    obtain ⟨m0, hm0, rfl⟩ := Submodule.mem_map.1 hm
    simp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe] at hmp hmx
    have hm0p : ∀ a, S.hT (F0.e a) m0 = 0 := by
      intro a
      rw [← hσ]
      exact (perpX hmp (hσX _ (Submodule.subset_span ⟨a, rfl⟩))).1
    obtain ⟨s, hs, l, hl, rfl⟩ := split_perp F0 ha hLa hΛa hm0 hm0p
    refine ⟨l, hl, ?_⟩
    have e1 : σ l = l' - ((l' - σ (s + l)) + σ s) := by rw [map_add]; abel
    rw [G_w σ (fun a => (hLa l hl a).1) (fun a => (hLa l hl a).2)]
    try simp only [LinearEquiv.coe_coe]
    rw [e1, map_sub, pr_spanE hb (Submodule.add_mem _ hmx (hσX _ hs)), sub_zero,
      pr_of_perp l' hle' (fun a => (hLb l' hl' a).2)]
  have hLL : La.map ((G F0.e fa fb σ).restrictScalars (𝓞 E)) = Lb := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]; intro l hl; exact hA l hl
    · intro l' hl'
      obtain ⟨l, hl, he⟩ := hB l' hl'
      exact ⟨l, hl, he⟩
  have g1 : (fun a => G F0.e fa fb σ (F0.e a)) = F0.e := funext (G_e σ ha)
  have g2 : (fun a => G F0.e fa fb σ (fa a)) = fb := funext (G_f σ ha)
  rw [hΛa, Submodule.map_sup, Submodule.map_sup, map_latSpan, map_latSpan, hLL, hΛb, g1, g2]
end Gen4
end GlobalTheory.SameInner
end
section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SameInner
section Gen5
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
open Formalism.L2.SG.Saturated
theorem exists_unip (F0 : FlagG S r T) (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (Λa Λb : Submodule (𝓞 E) S.V) (σ : S.V ≃ₗ[E] S.V) (hσ : ∀ x y, S.hT (σ x) (σ y) = S.hT x y)
    (hσe : ∀ i : Fin r, σ (F0.e i) - F0.e i ∈ F0.Xa i.val)
    (ha : IsSplitBy aa F0 Λa) (hb : IsSplitBy aa F0 Λb)
    (hL : Lsub (Formalism.HermitianLatticesTheory.gmap σ Λa) (⟨F0, F0.z⟩ : LFlag S r T) = Lsub Λb ⟨F0, F0.z⟩) :
    ∃ n : S.V ≃ₗ[E] S.V, n ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ (∀ j, ∀ x ∈ F0.Xa (j + 1), n x - x ∈ F0.Xa j) ∧
      (∀ x ∈ orth S F0.X, n x - x ∈ F0.X) ∧ Formalism.HermitianLatticesTheory.gmap (n * σ) Λa = Λb := by
  obtain ⟨fa, La, hfa, hefa, hLa, -, hΛa⟩ := ha
  obtain ⟨fb, Lb, hfb, hefb, hLb, -, hΛb⟩ := hb
  have dA : DualFr F0.e fa := ⟨F0.e_iso, hfa, hefa⟩
  have dB : DualFr F0.e fb := ⟨F0.e_iso, hfb, hefb⟩
  have hσX := sig_X σ hσe
  have hσX' := symm_mem σ hσX
  have hinj := G_inj σ hσ hσX' dA dB
  let Gl := LinearEquiv.ofInjectiveEndo (G F0.e fa fb σ) hinj
  have hGl : ∀ v, Gl v = G F0.e fa fb σ v := fun v => rfl
  have hσ' : ∀ x y, S.hT (σ.symm x) (σ.symm y) = S.hT x y := by
    intro x y; rw [← hσ]; simp
  refine ⟨Gl * σ.symm, ?_, ?_, ?_, ?_⟩
  · show ∀ x y, S.hT ((Gl * σ.symm) x) ((Gl * σ.symm) y) = S.hT x y
    intro x y
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hGl, hGl, G_isom σ hσ hσX' dA dB, hσ']
  · intro j x hx
    rw [LinearEquiv.mul_apply, hGl, G_X σ dA (hσX' _ (Xa_le_X F0 (j + 1) hx))]
    have h1 := sig_step σ hσe j x hx
    have e1 : σ.symm x - x = σ.symm (-(σ x - x)) := by simp [map_sub]
    rw [e1]
    exact symm_mem σ (sig_Xa σ hσe j) _ (Submodule.neg_mem _ h1)
  · intro x hx
    rw [LinearEquiv.mul_apply, hGl]
    exact G_perp σ hσ hσX hσX' dA dB ((perp_iff F0).1 hx)
  · have e2 : Gl * σ.symm * σ = Gl := by ext v; simp
    rw [e2]
    have e3 : (Gl : S.V →ₗ[E] S.V) = G F0.e fa fb σ := LinearMap.ext hGl
    unfold Formalism.HermitianLatticesTheory.gmap
    rw [e3]
    exact map_G_eq F0 dA dB hLa hLb hΛa hΛb σ hσ hσX hσX' hL
end Gen5
end GlobalTheory.SameInner
end
section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold
open Formalism.L2.SG.NGData
theorem sameInner_unip : ∀ (D : D7) (T : D.host.E) (F0 : FlagG (VS D) D.R.rS T) (Λa Λb : LV D) (σ : GV D),
    IsRowLat D F0 Λa → IsRowLat D F0 Λb → Adapt σ (lf D F0) (lf D F0) →
    Lsub (Formalism.HermitianLatticesTheory.gmap σ Λa) (lf D F0) = Lsub Λb (lf D F0) →
    ∃ n ∈ NRat (lf D F0), Formalism.HermitianLatticesTheory.gmap (n * σ) Λa = Λb := by
  intro D T F0 Λa Λb σ ha hb hσ hL
  have hσe : ∀ i : Fin D.R.rS, σ (F0.e i) - F0.e i ∈ F0.Xa i.val := by
    intro i
    have := hσ.2 i.castSucc
    simpa [frame, FlagG.fvec, Xflag] using this
  obtain ⟨n, h1, h2, h3, h4⟩ := GlobalTheory.SameInner.exists_unip F0 (Formalism.L2.SG.Saturated.aaS D) Λa Λb σ
    (fun x y => hσ.1 x y) hσe (GlobalTheory.SameInner.isSplitRow_of_rowLat D F0 Λa ha)
    (GlobalTheory.SameInner.isSplitRow_of_rowLat D F0 Λb hb) hL
  exact ⟨n, ⟨h1, h2, h3⟩, h4⟩
end GlobalTheory.Unfold
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.row_lattices_same_inner_differ_by_rational_unipotent : ∀ (D : D7) (T : D.host.E) (F0 : FlagG (VS D) D.R.rS T) (Λa Λb : LV D) (σ : GV D), IsRowLat D F0 Λa → IsRowLat D F0 Λb → Adapt σ (lf D F0) (lf D F0) → Lsub (Formalism.HermitianLatticesTheory.gmap σ Λa) (lf D F0) = Lsub Λb (lf D F0) → ∃ n ∈ NRat (lf D F0), Formalism.HermitianLatticesTheory.gmap (n * σ) Λa = Λb := by
  first | exact @GlobalTheory.Unfold.sameInner_unip | exact GlobalTheory.Unfold.sameInner_unip | (intros; apply GlobalTheory.Unfold.sameInner_unip <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
theorem stab_fix (hΛ : IsRowLat D F0 Λ) {γ : GV D} (hγ : γ ∈ stabF D F0) (hγΛ : Formalism.HermitianLatticesTheory.gmap γ Λ = Λ) :
    ∃ a ∈ A0 F0 Λ, ∀ y ∈ perpS (VS D) F0.X, a y - γ y ∈ F0.X := by
  obtain ⟨t, ht, htP, hσ⟩ := GlobalTheory.T.exists_isometry_unitriangularizing_flag_stabilizer D T F0 γ hγ
  have hγX := stab_mapsX hγ
  have hγP := stab_mapsP hγ
  have htX : ∀ x ∈ F0.X, t x ∈ F0.X := fun x hx => by
    have := add_mem (htP x (X_le_perp F0 hx)) hx
    simpa using this
  have htP' : ∀ y ∈ perpS (VS D) F0.X, t y ∈ perpS (VS D) F0.X := fun y hy => by
    have := add_mem (X_le_perp F0 (htP y hy)) hy
    simpa using this
  have hσX : F0.X.map ((t * γ : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V) = F0.X :=
    map_eq_of_mapsTo _ _ (fun x hx => htX _ (hγX x hx))
  have hγX' : F0.X.map (γ : (VS D).V →ₗ[D.host.E] (VS D).V) = F0.X := map_eq_of_mapsTo _ _ hγX
  have hL : Lsub (Formalism.HermitianLatticesTheory.gmap (t * γ) Λ) (lf D F0) = Lsub Λ (lf D F0) := by
    rw [Formalism.MainNotions.BridgeLemma₂.Lsub_gmap_of_isometry F0 _ hσ.1 hσX, GlobalTheory.Unfold.Model.gmap_mul,
      ← Formalism.MainNotions.BridgeLemma₂.Lsub_gmap_of_isometry F0 _ hγ.1 hγX', hγΛ]
    have hXL := Formalism.MainNotions.BridgeLemma₂.isotropic_le_Lsub F0 Λ
    have hLP : ∀ y ∈ Lsub Λ (lf D F0), y ∈ perpS (VS D) F0.X := fun y hy => by
      have := hy.2; rw [orth_eq] at this; exact this
    ext y
    rw [GlobalTheory.Unfold.Model.mem_gmap]
    constructor
    · intro hw
      have hwP := hLP _ hw
      have e : y = t.symm y + (t (t.symm y) - t.symm y) := by simp
      rw [e]
      exact add_mem hw (hXL (htP _ hwP))
    · intro hy
      have hyP := hLP _ hy
      have hwP := symm_mapsTo t _ htP' y hyP
      have e : t.symm y = y - (t (t.symm y) - t.symm y) := by simp
      rw [e]
      exact sub_mem hy (hXL (htP _ hwP))
  obtain ⟨n, hn, hnΛ⟩ := GlobalTheory.T.row_lattices_same_inner_differ_by_rational_unipotent D T F0 Λ Λ (t * γ) hΛ hΛ hσ hL
  refine ⟨n * (t * γ), ⟨⟨Subgroup.mul_mem _ hn.1 hσ.1, fun k => ?_⟩, hnΛ⟩, fun y hy => ?_⟩
  · have e : (n * (t * γ)) (frame (lf D F0) k) - frame (lf D F0) k =
        (n ((t * γ) (frame (lf D F0) k)) - (t * γ) (frame (lf D F0) k)) +
          ((t * γ) (frame (lf D F0) k) - frame (lf D F0) k) := by
      rw [mul_apply']; abel
    rw [e]
    refine add_mem ?_ (hσ.2 k)
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [frame_last]
      have hz : (t * γ) F0.z ∈ orth (VS D) (Xsp (lf D F0)) := by
        rw [orth_eq]
        have := add_mem (X_le_perp F0 (frameAdaptedIsometry_vector_sub_mem_flag F0 hσ)) (z_perp F0)
        simpa using this
      have := hn.2.2 _ hz
      show _ ∈ F0.Xa (Fin.last D.R.rS).val
      rw [Fin.val_last, Xa_top]
      exact this
    · rw [frame_cs]
      have he : (t * γ) (F0.e i) ∈ F0.Xa (i.1 + 1) :=
        adapt_mapsTo F0 hσ _ _ (Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩)
      have := hn.2.1 i.1 _ he
      simpa using this
  · have e : (n * (t * γ)) y - γ y = (n (t (γ y)) - t (γ y)) + (t (γ y) - γ y) := by
      rw [mul_apply', mul_apply']; abel
    rw [e]
    refine add_mem (hn.2.2 _ ?_) (htP _ (hγP y hy))
    rw [orth_eq]; exact htP' _ (hγP y hy)
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
theorem range_eq (hΛ : IsRowLat D F0 Λ) : Set.range (toFun' F0 ∘ indU F0 Λ) = autLz D F0 Λ := by
  ext ψ
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨γ, hγ, hγΛ, hγa⟩ := lift_fix hΛ a.2
    refine ⟨γ, hγ, hγΛ, fun x hx => ?_⟩
    show ind F0 Λ a (Submodule.Quotient.mk x) = _
    rw [ind_apply_mk, mk_eq_iff, ← neg_sub]
    exact neg_mem (hγa x.1 x.2)
  · rintro ⟨γ, hγ, hγΛ, hψ⟩
    obtain ⟨a, ha, hag⟩ := stab_fix hΛ hγ hγΛ
    refine ⟨⟨a, ha⟩, ?_⟩
    funext w
    induction w using Submodule.Quotient.induction_on with
    | H x =>
      have hx : γ x.1 ∈ perpS (VS D) F0.X := stab_mapsP hγ x.1 x.2
      show ind F0 Λ ⟨a, ha⟩ (Submodule.Quotient.mk x) = ψ (Submodule.Quotient.mk x)
      rw [hψ x hx, ind_apply_mk, mk_eq_iff]
      exact hag x.1 x.2
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
theorem main_gen (hΛ : IsRowLat D F0 Λ) (hfin : (autLz D F0 Λ).Finite) :
    ∃ A N : Subgroup (GV D), (A : Set (GV D)) = Aut0 (lf D F0) Λ ∧ (N : Set (GV D)) = NLam Λ (lf D F0) ∧ N ≤ A ∧
      (∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) ∧ N.relIndex A = Nat.card (autLz D F0 Λ) ∧
        0 < Nat.card (autLz D F0 Λ) := by
  have h1 : Nat.card (indU F0 Λ).range = Nat.card (Set.range (indU F0 Λ)) := by
    rw [← MonoidHom.coe_range]; rfl
  have h2 : Nat.card (Set.range (toFun' F0 ∘ indU F0 Λ)) = Nat.card (Set.range (indU F0 Λ)) := by
    rw [Set.range_comp]; exact Nat.card_image_of_injective (toFun'_inj F0) _
  refine ⟨A0 F0 Λ, NU F0 Λ, rfl, NU_coe F0 Λ, Subgroup.map_subtype_le _, NU_conj F0 Λ, ?_, ?_⟩
  · rw [Subgroup.relIndex, NU_subgroupOf, Subgroup.index_ker, h1, ← h2, range_eq hΛ]
  · haveI : Finite (autLz D F0 Λ) := hfin.to_subtype
    haveI : Nonempty (autLz D F0 Λ) := by
      rw [← range_eq hΛ]; exact ⟨⟨_, 1, rfl⟩⟩
    exact Nat.card_pos
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem GlobalTheory.AutQuot.autQuot : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ Λ ∈ Y.what₂ u,
    ∃ A N : Subgroup (GV D), (A : Set (GV D)) = Aut0 (lf D (X.Fu u)) Λ ∧ (N : Set (GV D)) = NLam Λ (lf D (X.Fu u)) ∧
      N ≤ A ∧ (∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) ∧ N.relIndex A = Nat.card (autLz D (X.Fu u) Λ) ∧
        0 < Nat.card (autLz D (X.Fu u) Λ) := by
  intro D X Y u _ Λ hΛ
  have hR : IsRowLat D (X.Fu u) Λ := (Y.rowsOK u).1 Λ hΛ
  exact GlobalTheory.AutQuot.main_gen hR
    (_root_.automorphism_lattice_finite D (D.sp.Y_sig 0) _ (D.mem u).A.T_prime.pos (X.Fu u) Λ hR)
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ Λ ∈ Y.what₂ u, ∃ A N : Subgroup (GV D), (A : Set (GV D)) = Aut0 (lf D (X.Fu u)) Λ ∧ (N : Set (GV D)) = NLam Λ (lf D (X.Fu u)) ∧ N ≤ A ∧ (∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) ∧ N.relIndex A = Nat.card (autLz D (X.Fu u) Λ) ∧ 0 < Nat.card (autLz D (X.Fu u) Λ) := by
  first | exact @GlobalTheory.AutQuot.autQuot | exact GlobalTheory.AutQuot.autQuot | (intros; apply GlobalTheory.AutQuot.autQuot <;> assumption)
