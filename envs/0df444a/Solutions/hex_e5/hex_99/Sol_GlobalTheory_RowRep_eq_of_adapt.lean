-- Prove2me | solution 1 for GlobalTheory.RowRep.eq_of_adapt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:08:07.364297+00:00
-- url     : https://prove2.me/submissions/f0b06fe1-97e1-4263-90e0-9df51a37d7ed

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowRepresentativesUpToFrameAdaptedIsometry
import Theorems.hex_47.hex_70.Thm_GlobalTheory_RowRep_hT_chg
import Theorems.hex_70.hex_29.Thm_GlobalTheory_RowRep_chg_chg
import Theorems.hex_b5.hex_13.Thm_GlobalTheory_RowRep_chg_e
import Theorems.hex_9c.hex_a4.Thm_GlobalTheory_RowRep_chg_apply_of_orthogonal
import Theorems.hex_92.hex_29.Thm_GlobalTheory_RowRep_chg_mem
import Theorems.hex_3e.hex_b9.Thm_Formalism_L2_SG_Pf_Xflag_le_X
import Theorems.hex_87.hex_d6.Thm_Formalism_L2_SG_Pf_frame_castSucc_sat
import Theorems.hex_b6.hex_1d.Thm_Formalism_L2_SG_Pf_frame_last_sat
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_f1.hex_b6.Thm_Formalism_L2_SG_Pf_gmap_one_sat
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act Formalism.L2.SG.Saturated
open GlobalTheory GlobalTheory.RowRep
open Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
  Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word)
namespace GlobalTheory.RowRep
theorem _root_.solution (Λ : LV D) (hΛ : Λ ∈ Y.what₂ u) (Λ' : LV D) (hΛ' : Λ' ∈ Y.what₂ u) (σ : GV D)
    (hσ : Adapt σ (lf D (X.Fu u)) (lf D (X.Fu u))) (hσΛ : Formalism.HermitianLatticesTheory.gmap σ Λ' = Λ) : Λ' = Λ := by
  obtain ⟨f, L, hff, hef, hLp, hzL, hsplit⟩ := Y.split u Λ hΛ
  obtain ⟨f', L', hff', hef', hLp', hzL', hsplit'⟩ := Y.split u Λ' hΛ'
  have hee := (X.Fu u).e_iso
  obtain ⟨hσi, hσf⟩ := hσ
  have he : ∀ b, σ ((X.Fu u).e b) ∈ Submodule.span D.host.E (Set.range (X.Fu u).e) := fun b => by
    have h := hσf (Fin.castSucc b)
    rw [frame_castSucc_sat] at h
    have h2 : σ ((X.Fu u).e b) - (X.Fu u).e b ∈ Xsp (lf D (X.Fu u)) := Xflag_le_X (lf D (X.Fu u)) _ h
    have h3 : σ ((X.Fu u).e b) - (X.Fu u).e b + (X.Fu u).e b ∈ Xsp (lf D (X.Fu u)) :=
      Submodule.add_mem _ h2 (Submodule.subset_span ⟨b, rfl⟩)
    rw [sub_add_cancel] at h3
    exact h3
  have hX : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e),
      σ x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e) := by
    have : Submodule.span D.host.E (Set.range (X.Fu u).e) ≤
        (Submodule.span D.host.E (Set.range (X.Fu u).e)).comap (σ : (VS D).V →ₗ[D.host.E] (VS D).V) :=
      Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact he b)
    exact fun x hx => this hx
  have hmap : (Submodule.span D.host.E (Set.range (X.Fu u).e)).map (σ : (VS D).V →ₗ[D.host.E] (VS D).V) =
      Submodule.span D.host.E (Set.range (X.Fu u).e) := by
    have hle : (Submodule.span D.host.E (Set.range (X.Fu u).e)).map (σ : (VS D).V →ₗ[D.host.E] (VS D).V) ≤
        Submodule.span D.host.E (Set.range (X.Fu u).e) :=
      Submodule.map_le_iff_le_comap.2 (fun x hx => hX x hx)
    exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq σ _)
  have hX' : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e),
      σ.symm x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e) := fun x hx => by
    rw [← hmap, Submodule.mem_map_equiv] at hx
    exact hx
  have hz : σ (X.Fu u).z - (X.Fu u).z ∈ Submodule.span D.host.E (Set.range (X.Fu u).e) := by
    have h := hσf (Fin.last _)
    rw [frame_last_sat] at h
    have h2 : σ (X.Fu u).z - (X.Fu u).z ∈ Xsp (lf D (X.Fu u)) := Xflag_le_X (lf D (X.Fu u)) _ h
    exact h2
  have hσs : σ.symm ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := inv_mem hσi
  have hXs' : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e),
      σ.symm.symm x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e) := fun x hx => by
    rw [LinearEquiv.symm_symm]; exact hX x hx
  let γ : GV D := LinearEquiv.ofLinear (chg (X.Fu u).e f f' σ) (chg (X.Fu u).e f' f σ.symm)
    (LinearMap.ext fun v => by
      have := chg_chg hee hff' hef' hff hef hσs hXs' v
      rw [LinearEquiv.symm_symm] at this
      exact this)
    (LinearMap.ext fun v => chg_chg hee hff hef hff' hef' hσi hX' v)
  have hγe : ∀ b, γ ((X.Fu u).e b) = (X.Fu u).e b := fun b => chg_e hee hef' b
  have hγz : γ (X.Fu u).z = (X.Fu u).z :=
    chg_apply_of_orthogonal hee hef _ (fun a => ⟨(X.Fu u).z_orth a, (hLp' _ hzL' a).2⟩) (fun a => (hLp _ hzL a).2) hz
  have hγ : γ ∈ stabF D (X.Fu u) := by
    refine ⟨fun v w => hT_chg hee hff hef hff' hef' hσi hX' v w, fun j => ?_, hγz⟩
    rw [FlagG.Xa, Submodule.map_span, Set.image_image]
    congr 1
    exact Set.image_congr fun i _ => hγe i
  have hσΛ1 : ∀ v ∈ Λ', σ v ∈ Λ := fun v hv => by rw [← hσΛ]; exact (gmap_apply_mem σ Λ' v).2 hv
  have hσΛ2 : ∀ v ∈ Λ, σ.symm v ∈ Λ' := fun v hv => by rw [← hσΛ, mem_gmap_iff] at hv; exact hv
  have hγΛ : Formalism.HermitianLatticesTheory.gmap γ Λ' = Λ := by
    ext x
    rw [mem_gmap_iff]
    constructor
    · intro h
      have h1 : γ (γ.symm x) ∈ Λ := chg_mem hee hff hef hff' hef' (aaS D) hsplit hLp hsplit' hLp' hσΛ1 _ h
      rwa [LinearEquiv.apply_symm_apply] at h1
    · intro h
      exact chg_mem hee hff' hef' hff hef (aaS D) hsplit' hLp' hsplit hLp hσΛ2 _ h
  have hone : (1 : GV D) ∈ stabF D (X.Fu u) := by
    refine ⟨one_mem _, fun j => ?_, rfl⟩
    rw [show ((1 : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V) = LinearMap.id from rfl, Submodule.map_id]
  obtain ⟨Λ0, -, huniq⟩ := (Y.rowsOK u).2 Λ ((Y.rowsOK u).1 Λ hΛ)
  rw [huniq Λ' ⟨hΛ', γ, hγ, hγΛ⟩, huniq Λ ⟨hΛ, 1, hone, gmap_one_sat Λ⟩]
end GlobalTheory.RowRep
