-- Prove2me | solution 1 for GlobalTheory.RowRep.exists_adapt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:30:55.012174+00:00
-- url     : https://prove2.me/submissions/e7858c07-607d-42da-9449-19d140b1a721

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowRepresentativesUpToFrameAdaptedIsometry
import Theorems.hex_c7.hex_76.Thm_Formalism_L2_SG_Pf_Act_gmap_lequiv
import Theorems.hex_6d.hex_6d.Thm_Formalism_L2_SG_Pf_Act_latSpan_le_span
import Theorems.hex_41.hex_10.Thm_Formalism_L2_SG_Pf_Act_lequiv_e
import Theorems.hex_3c.hex_44.Thm_Formalism_L2_SG_Pf_Act_lequiv_isom
import Theorems.hex_f6.hex_cc.Thm_Formalism_L2_SG_Pf_Act_lmap_perp
import Theorems.hex_87.hex_d6.Thm_Formalism_L2_SG_Pf_frame_castSucc_sat
import Theorems.hex_b6.hex_1d.Thm_Formalism_L2_SG_Pf_frame_last_sat
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0e.hex_77.Thm_P2M_Formalism_L2_SG_Pf_Xa_r__bfda22a3310e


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act Formalism.L2.SG.Saturated
open GlobalTheory GlobalTheory.RowRep
open Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
  Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word)
namespace GlobalTheory.RowRep
theorem _root_.solution (Λ : LV D) (hΛ : IsRowLat D (X.Fu u) Λ) :
    ∃ Λ' ∈ Y.what₂ u, ∃ σ, Adapt σ (lf D (X.Fu u)) (lf D (X.Fu u)) ∧ Formalism.HermitianLatticesTheory.gmap σ Λ' = Λ := by
  obtain ⟨Λ', ⟨hΛ'm, δ, ⟨hδi, hδX, hδz⟩, hδΛ⟩, -⟩ := (Y.rowsOK u).2 Λ hΛ
  obtain ⟨f, L, hff, hef, hLp, hzL, hsplit⟩ := Y.split u Λ' hΛ'm
  have hee := (X.Fu u).e_iso
  obtain ⟨-, ⟨-, hunΛ', -, -⟩, hXΛ'⟩ := (Y.rowsOK u).1 Λ' hΛ'm
  obtain ⟨-, -, hXΛ⟩ := hΛ
  have hXX : ((X.Fu u).X).map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = (X.Fu u).X := by
    rw [← Xa_r' (X.Fu u)]; exact hδX _
  have hXd : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e),
      δ x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e) := fun x hx => by
    change δ x ∈ (X.Fu u).X
    rw [← hXX]
    exact Submodule.mem_map_of_mem hx
  have hXs : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e),
      δ.symm x ∈ Submodule.span D.host.E (Set.range (X.Fu u).e) := fun x hx => by
    change x ∈ (X.Fu u).X at hx
    rw [← hXX, Submodule.mem_map_equiv] at hx
    exact hx
  have hlatΛ' : latSpan (aaS D) (X.Fu u).e ≤ Λ' := by
    rw [hsplit]; exact le_sup_left.trans le_sup_left
  have hXLam : ∀ x ∈ latSpan (aaS D) (X.Fu u).e, x ∈ XLam Λ' (lf D (X.Fu u)) := fun x hx =>
    ⟨hlatΛ' hx, latSpan_le_span _ _ x hx⟩
  have hδ1 : ∀ x ∈ latSpan (aaS D) (X.Fu u).e, δ.symm x ∈ Λ' := fun x hx => by
    have h1 : x ∈ XLam Λ (lf D (X.Fu u)) := (hXΛ'.trans hXΛ.symm).le (hXLam x hx)
    have h2 : x ∈ Formalism.HermitianLatticesTheory.gmap δ Λ' := by rw [hδΛ]; exact h1.1
    rwa [mem_gmap_iff] at h2
  have hδ2 : ∀ x ∈ latSpan (aaS D) (X.Fu u).e, δ.symm.symm x ∈ Λ' := fun x hx => by
    rw [LinearEquiv.symm_symm]
    have hx' := hXLam x hx
    have h1 : δ x ∈ XLam Λ (lf D (X.Fu u)) := by
      refine ⟨?_, hXd x hx'.2⟩
      rw [← hδΛ]
      exact (gmap_apply_mem δ Λ' x).2 hx'.1
    exact ((hXΛ.trans hXΛ'.symm).le h1).1
  let a := lequiv hee hff hef (δ := δ.symm) (inv_mem hδi) hXs
  have ha : Formalism.HermitianLatticesTheory.gmap a Λ' = Λ' :=
    gmap_lequiv hee hff hef (inv_mem hδi) hXs (aaS D) hsplit hLp hunΛ' hδ1 hδ2
  have hγe : ∀ b, (δ * a) ((X.Fu u).e b) = (X.Fu u).e b := fun b => by
    show δ (a ((X.Fu u).e b)) = (X.Fu u).e b
    rw [show a ((X.Fu u).e b) = δ.symm ((X.Fu u).e b) from lequiv_e hee hff hef (inv_mem hδi) hXs b,
      LinearEquiv.apply_symm_apply]
  have hγz : (δ * a) (X.Fu u).z = (X.Fu u).z := by
    show δ (a (X.Fu u).z) = (X.Fu u).z
    rw [show a (X.Fu u).z = (X.Fu u).z from lmap_perp _ (hLp _ hzL), hδz]
  refine ⟨Λ', hΛ'm, δ * a, ⟨mul_mem hδi (lequiv_isom hee hff hef (inv_mem hδi) hXs), fun b => ?_⟩, ?_⟩
  · have hfix : (δ * a) (frame (lf D (X.Fu u)) b) = frame (lf D (X.Fu u)) b := by
      refine Fin.lastCases ?_ (fun i => ?_) b
      · rw [frame_last_sat]; exact hγz
      · rw [frame_castSucc_sat]; exact hγe i
    rw [hfix, sub_self]
    exact Submodule.zero_mem _
  · rw [gmap_mul_sat, ha, hδΛ]
end GlobalTheory.RowRep
