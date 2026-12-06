-- Prove2me | solution 1 for GlobalTheory.T.same_row_doubleCoset_inner_data_one_rational_class
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:11:34.269653+00:00
-- url     : https://prove2.me/submissions/1c6ae9b3-e4d5-4e02-abcd-0c9ad0daaf3f

import Mathlib
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_5e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClassStatement
import Theorems.hex_5a.hex_ac.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_ptMat_det
import Theorems.hex_95.hex_5d.Thm_GlobalTheory_KeyRel_app_inv
import Theorems.hex_cd.hex_76.Thm_GlobalTheory_KeyRel_frame_mapLF
import Theorems.hex_44.hex_72.Thm_GlobalTheory_KeyRel_gdat_eq_of_corr
import Theorems.hex_88.hex_4c.Thm_GlobalTheory_KeyRel_gmap_mul
import Theorems.hex_a8.hex_2e.Thm_GlobalTheory_KeyRel_gmap_one
import Theorems.hex_b8.hex_bd.Thm_GlobalTheory_KeyRel_inv_app
import Theorems.hex_d8.hex_d3.Thm_GlobalTheory_KeyRel_lrep_map
import Theorems.hex_21.hex_44.Thm_GlobalTheory_KeyRel_ngx_map
import Theorems.hex_bf.hex_c0.Thm_GlobalTheory_KeyRel_nrat_inv_orth
import Theorems.hex_da.hex_20.Thm_GlobalTheory_KeyRel_nrat_tri
import Theorems.hex_1d.hex_78.Thm_GlobalTheory_KeyRel_orth_map
import Theorems.hex_a3.hex_d1.Thm_GlobalTheory_KeyRel_tri_comp
import Theorems.hex_7b.hex_39.Thm_GlobalTheory_KeyRel_tri_inv
import Theorems.hex_19.hex_55.Thm_GlobalTheory_KeyRel_xsp_map_of_tri
import Theorems.hex_c7.hex_90.Thm_GlobalTheory_T_term_row_double_coset_eq_iff_isometries
import Theorems.hex_3b.hex_61.Thm_GlobalTheory_Unfold_Inter_X_le_range
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_Unfold_Inter_det_ne_of_om
import Theorems.hex_6a.hex_fd.Thm_GlobalTheory_Unfold_Inter_fvec_mem
import Theorems.hex_d9.hex_44.Thm_GlobalTheory_Unfold_Inter_gram_inj
import Theorems.hex_f8.hex_22.Thm_GlobalTheory_Unfold_Inter_half
import Theorems.hex_e3.hex_8b.Thm_GlobalTheory_Unfold_Inter_hsymm
import Theorems.hex_c6.hex_a2.Thm_GlobalTheory_Unfold_Inter_map_M
import Theorems.hex_47.hex_84.Thm_GlobalTheory_Unfold_Inter_mapsTo_twoFlagFramesOrthogonal_of_isometry
import Theorems.hex_67.hex_96.Thm_GlobalTheory_Unfold_Inter_mem_W
import Theorems.hex_79.hex_8b.Thm_GlobalTheory_Unfold_Inter_mem_orth
import Theorems.hex_18.hex_e3.Thm_GlobalTheory_Unfold_Inter_range_le_M
import Theorems.hex_ce.hex_8b.Thm_GlobalTheory_Unfold_Inter_unip_of
import Theorems.hex_9b.hex_f8.Thm_GlobalTheory_Unfold_Inter_zhat_swap
import Theorems.hex_8b.hex_fd.Thm_P2M_GlobalTheory_KeyRel_map_mul__86d9741dc8fe
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.Inter
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
lemma Fix.onM {F : FlagG S r T} {F' : FlagG S r T'} {h : S.V ≃ₗ[E] S.V} (hh : Fix F F' h) :
    ∀ m ∈ Msp F F', h m = m := by
  rintro _ ⟨⟨c, c'⟩, rfl⟩
  simp [comb, Fintype.linearCombination_apply, map_sum, hh.2.1, hh.2.2]
end Gen
end GlobalTheory.Unfold.Inter
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.Inter
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
lemma isCompl_MW (F : FlagG S r T) (F' : FlagG S r T') (hD : (Zhat F F').det ≠ 0) (hG : Gflag F F' ≠ 0) :
    IsCompl (Msp F F') (Wsp F F') := by
  set Φ := ((pair F).prod (pair F')) ∘ₗ ((comb F).coprod (comb F')) with hΦ
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, c'⟩ hc
    have := gram_inj F F' hD hG c c' (congrArg Prod.fst hc) (congrArg Prod.snd hc)
    rw [this.1, this.2]; rfl
  have hsurj : Function.Surjective Φ := LinearMap.injective_iff_surjective.mp hinj
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨c, rfl⟩ hx
    have : c = 0 := hinj (by rw [map_zero]; exact hx)
    rw [this, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := hsurj (((pair F).prod (pair F')) v)
    refine Submodule.mem_sup.mpr ⟨_, ⟨c, rfl⟩, v - ((comb F).coprod (comb F')) c, ?_, by abel⟩
    rw [Wsp, LinearMap.mem_ker, map_sub, ← hc]
    exact sub_self _
end Gen
end GlobalTheory.Unfold.Inter
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.Inter
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
lemma range_le_M' (F : FlagG S r T) (F' : FlagG S r T') : LinearMap.range (comb F') ≤ Msp F F' := by
  rintro _ ⟨c, rfl⟩; exact ⟨(0, c), by simp⟩
end Gen
end GlobalTheory.Unfold.Inter
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.Inter
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
theorem inter_gen (F : FlagG S r T) (F' : FlagG S r T') (hD : (Zhat F F').det ≠ 0) (hG : Gflag F F' ≠ 0)
    (s : S.V ≃ₗ[E] S.V) (hi : s ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hs : Stab s F) (hs' : Stab s F') :
    ∃! h, Fix F F' h ∧ Unip F (h⁻¹ * s) ∧ Unip F' (h⁻¹ * s) := by
  have hc := isCompl_MW F F' hD hG
  have hD' : (Zhat F' F).det ≠ 0 := by
    rw [zhat_swap F F', Matrix.det_conjTranspose]; exact star_ne_zero.mpr hD
  have hsW := mapsTo_twoFlagFramesOrthogonal_of_isometry hi (map_M hs hs')
  have hdec : ∀ x, ∃ m ∈ Msp F F', ∃ w ∈ Wsp F F', m + w = x := fun x =>
    Submodule.mem_sup.mp (by rw [hc.sup_eq_top]; trivial)
  have hMW : ∀ w ∈ Wsp F F', ∀ m ∈ Msp F F', S.hT m w = 0 := fun w hw => (mem_W F F' w).mp hw
  have hWM : ∀ w ∈ Wsp F F', ∀ m ∈ Msp F F', S.hT w m = 0 := fun w hw m hm => by
    rw [hsymm, hMW w hw m hm, star_zero]
  have hXM : F.X ≤ Msp F F' := (X_le_range F).trans (range_le_M F F')
  have hXM' : F'.X ≤ Msp F F' := (X_le_range F').trans (range_le_M' F F')
  let h0 : S.V →ₗ[E] S.V :=
    LinearMap.ofIsCompl hc (Msp F F').subtype ((s : S.V →ₗ[E] S.V) ∘ₗ (Wsp F F').subtype)
  have h0M : ∀ m ∈ Msp F F', h0 m = m := fun m hm => LinearMap.ofIsCompl_apply_left hc ⟨m, hm⟩
  have h0W : ∀ w ∈ Wsp F F', h0 w = s w := fun w hw => LinearMap.ofIsCompl_apply_right hc ⟨w, hw⟩
  have hiso : ∀ x y, S.hT (h0 x) (h0 y) = S.hT x y := by
    intro x y
    obtain ⟨m, hm, w, hw, rfl⟩ := hdec x
    obtain ⟨m', hm', w', hw', rfl⟩ := hdec y
    simp only [map_add, LinearMap.add_apply, h0M _ hm, h0M _ hm', h0W _ hw, h0W _ hw', hi w w',
      hMW _ hw' _ hm, hMW _ (hsW _ hw') _ hm, hWM _ hw _ hm', hWM _ (hsW _ hw) _ hm']
  have hinj : Function.Injective h0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine S.nondeg.1 x fun y => ?_
    rw [← hiso, hx]; simp
  let h : S.V ≃ₗ[E] S.V := LinearEquiv.ofInjectiveEndo h0 hinj
  have hh : h ∈ Formalism.HermitianLatticesTheory.isom S.hT := hiso
  refine ⟨h, ⟨⟨hh, fun a => h0M _ (range_le_M F F' (fvec_mem F a)),
    fun a => h0M _ (range_le_M' F F' (fvec_mem F' a))⟩, ?_, ?_⟩, ?_⟩
  · refine unip_of hi hh hs _ _ hc hXM h0M h0W hMW ?_
    rintro _ ⟨⟨c, c'⟩, rfl⟩ ho
    exact half hi hD hs hs' c c' ho
  · refine unip_of hi hh hs' _ _ hc hXM' h0M h0W hMW ?_
    rintro _ ⟨⟨c, c'⟩, rfl⟩ ho
    rw [LinearMap.coprod_apply, add_comm (comb F c)] at ho ⊢
    exact half hi hD' hs' hs c' c ho
  · rintro g ⟨hg, hn, -⟩
    ext x
    obtain ⟨m, hm, w, hw, rfl⟩ := hdec x
    have hgM : ∀ m ∈ Msp F F', g⁻¹ m = m := fun m hm => by
      rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq, hg.onM m hm]
    have h1 : g⁻¹ (s w) ∈ Wsp F F' :=
      mapsTo_twoFlagFramesOrthogonal_of_isometry (inv_mem hg.1) (fun m hm => by rw [hgM m hm]; exact hm) _ (hsW w hw)
    have h2 : g⁻¹ (s w) - w ∈ F.X := hn.2.2 w ((mem_orth _ _).mpr fun u hu => hMW w hw u (hXM hu))
    have h3 : g⁻¹ (s w) - w = 0 := Submodule.disjoint_def.mp hc.disjoint _ (hXM h2) (sub_mem h1 hw)
    rw [sub_eq_zero, LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq] at h3
    show g (m + w) = h0 (m + w)
    rw [map_add, map_add, h0M m hm, h0W w hw, hg.onM m hm, h3]
end Gen
end GlobalTheory.Unfold.Inter
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.Inter
theorem common_stabiliser : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ s, Adapt s F F → Adapt s F' F' → ∃! h, h ∈ H0 F F' ∧ h⁻¹ * s ∈ NRat F ∧ h⁻¹ * s ∈ NRat F' := by
  intro D X Y u u' F F' w hZ hG s hs hs'
  exact inter_gen F.fl F'.fl (det_ne_of_om (by rw [hZ]; exact Formalism.L2.SG.Pf.StabilizerIndexVolumes.ptMat_det w)) hG s hs.1 hs.2 hs'.2
end GlobalTheory.Unfold.Inter
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.existsUnique_isometryFixingBothFrames_of_frameAdapted : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ s, Adapt s F F → Adapt s F' F' → ∃! h, h ∈ H0 F F' ∧ h⁻¹ * s ∈ NRat F ∧ h⁻¹ * s ∈ NRat F' := by
  first | exact @GlobalTheory.Unfold.Inter.common_stabiliser | exact GlobalTheory.Unfold.Inter.common_stabiliser | (intros; apply GlobalTheory.Unfold.Inter.common_stabiliser <;> assumption)
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.KeyRel
variable {D : D7}
theorem same_key_lrel : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (t t' : TauC Y u u') (Λ₁ Λ₂ : LV D), TG F F' t Λ₁ → TG F F' t' Λ₂ → key t = key t' → LRel F F' Λ₁ Λ₂ := by
  intro D X Y u u' F F' w hZ hG t t' Λ₁ Λ₂ hT1 hT2 hk
  obtain ⟨g1, hA1, hA1', rfl⟩ := hT1
  obtain ⟨g2, hA2, hA2', rfl⟩ := hT2
  obtain ⟨hl, hl', ⟨n, hn, n', hn', heq⟩, hio⟩ := (GlobalTheory.T.term_row_double_coset_eq_iff_isometries D X Y u u' t t').1 hk
  have hγ1 : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hγ2 : t'.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t'.rep.2.2.1
  have hΛ1 : Formalism.HermitianLatticesTheory.gmap t.lin t.lam' = t.lam := t.rep.2.2.2.1
  have hΛ2 : Formalism.HermitianLatticesTheory.gmap t'.lin t'.lam' = t'.lam := t'.rep.2.2.2.1
  have fr1 : ∀ a : Fin (D.R.rS + 1), t.lin (frame (lf D (X.Fu u')) a) - frame t.frame a ∈ Xflag t.frame a.val := by
    intro a; show _ - frame (mapLF t.lin (lf D (X.Fu u'))) a ∈ _
    rw [frame_mapLF _ _ hγ1, sub_self]; exact zero_mem _
  have fr2 : ∀ a : Fin (D.R.rS + 1), t'.lin (frame (lf D (X.Fu u')) a) - frame t'.frame a ∈ Xflag t'.frame a.val := by
    intro a; show _ - frame (mapLF t'.lin (lf D (X.Fu u'))) a ∈ _
    rw [frame_mapLF _ _ hγ2, sub_self]; exact zero_mem _
  have hn_eq : n = t'.lin * (n'⁻¹ * t.lin⁻¹) := by rw [heq]; group
  have hnT : ∀ a : Fin (D.R.rS + 1), n (frame t.frame a) - frame t'.frame a ∈ Xflag t'.frame a.val := by
    rw [hn_eq]
    exact tri_comp (tri_comp (tri_inv _ _ _ fr1) (tri_inv _ _ _ (nrat_tri _ _ hn'))) fr2
  set s : GV D := g2 * (n * g1⁻¹) with hs
  have hsI : s ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
    Subgroup.mul_mem _ hA2.1 (Subgroup.mul_mem _ hn.1 (Subgroup.inv_mem _ hA1.1))
  have hs1 : Adapt s F F := ⟨hsI, tri_comp (tri_comp (tri_inv _ _ _ hA1.2) (nrat_tri _ _ hn)) hA2.2⟩
  have hs2 : Adapt s F' F' := ⟨hsI, tri_comp (tri_comp (tri_inv _ _ _ hA1'.2) hnT) hA2'.2⟩
  obtain ⟨h, ⟨hH, hm, hm'⟩, -⟩ := GlobalTheory.T.existsUnique_isometryFixingBothFrames_of_frameAdapted D X Y u u' F F' w hZ hG s hs1 hs2
  refine ⟨h, hH, ?_⟩
  rw [← hl, ← gmap_mul]

  have hhF : ∀ a : Fin (D.R.rS + 1), h (frame F a) - frame F a ∈ Xflag F a.val := by
    intro a; rw [hH.2.1 a, sub_self]; exact zero_mem _
  have hhF' : ∀ a : Fin (D.R.rS + 1), h (frame F' a) - frame F' a ∈ Xflag F' a.val := by
    intro a; rw [hH.2.2 a, sub_self]; exact zero_mem _
  have hg1X := (xsp_map_of_tri _ _ _ hA1.2).1
  have hg1Y := (xsp_map_of_tri _ _ _ hA1'.2).1
  have hg2X := (xsp_map_of_tri _ _ _ hA2.2).1
  have hg2Y := (xsp_map_of_tri _ _ _ hA2'.2).1
  have hhU := (xsp_map_of_tri _ _ _ hhF).1
  have hhU' := (xsp_map_of_tri _ _ _ hhF').1
  have hY1 := (xsp_map_of_tri _ _ _ fr1).1
  have hY2 := (xsp_map_of_tri _ _ _ fr2).1
  have hKI : h * g1 ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := Subgroup.mul_mem _ hH.1 hA1.1
  have hKX : (Xsp (lf D (X.Fu u))).map ((h * g1 : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp F := by
    rw [map_mul', hg1X]; exact hhU
  have hKY : (Xsp t.frame).map ((h * g1 : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp F' := by
    rw [map_mul', hg1Y]; exact hhU'
  have hβI : t'.lin * t.lin⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := Subgroup.mul_mem _ hγ2 (Subgroup.inv_mem _ hγ1)
  have hYY := (xsp_map_of_tri _ _ _ (tri_comp (tri_inv _ _ _ fr1) fr2)).1
  have hβΛ : Formalism.HermitianLatticesTheory.gmap (t'.lin * t.lin⁻¹) t.lam = t.lam := by
    have e1 : Formalism.HermitianLatticesTheory.gmap t.lin⁻¹ t.lam = t.lam' := by
      rw [← hΛ1, ← gmap_mul, inv_mul_cancel, gmap_one]
    rw [gmap_mul, e1, hl', hΛ2, hl]
  have hms : ∀ y, h ((h⁻¹ * s) y) = s y := by
    intro y; show (h * (h⁻¹ * s)) y = s y; rw [mul_inv_cancel_left]
  have hsg : ∀ x, s (g1 x) = g2 (n x) := by
    intro x; show g2 (n (g1⁻¹ (g1 x))) = _; rw [inv_app]

  have F1 : ∀ x ∈ orth (VS D) (Xsp (lf D (X.Fu u))), (h * g1) x - g2 x ∈ Xsp F := by
    intro x hx
    have e1 : g1 x ∈ orth (VS D) (Xsp F) := by have := (orth_map g1 hA1.1 _ x).2 hx; rw [hg1X] at this; exact this
    have e2 : (h⁻¹ * s) (g1 x) - g1 x ∈ Xsp F := hm.2.2 _ e1
    have e3 : h (g1 x - (h⁻¹ * s) (g1 x)) ∈ Xsp F := by
      rw [← hhU]; refine Submodule.mem_map_of_mem ?_
      rw [← neg_sub]; exact neg_mem e2
    have e5 : g2 (n x - x) ∈ Xsp F := by
      have := Submodule.mem_map_of_mem (f := (g2 : (VS D).V →ₗ[D.host.E] (VS D).V)) (hn.2.2 x hx); rw [hg2X] at this; exact this
    have e : (h * g1) x - g2 x = h (g1 x - (h⁻¹ * s) (g1 x)) + g2 (n x - x) := by
      rw [map_sub, map_sub, hms, hsg]; show h (g1 x) - g2 x = _; abel
    rw [e]; exact add_mem e3 e5
  have F2 : ∀ x ∈ orth (VS D) (Xsp t.frame), (h * g1) x - g2 ((t'.lin * t.lin⁻¹) x) ∈ Xsp F' := by
    intro x hx
    have e1 : g1 x ∈ orth (VS D) (Xsp F') := by have := (orth_map g1 hA1.1 _ x).2 hx; rw [hg1Y] at this; exact this
    have e2 : (h⁻¹ * s) (g1 x) - g1 x ∈ Xsp F' := hm'.2.2 _ e1
    have e3 : h (g1 x - (h⁻¹ * s) (g1 x)) ∈ Xsp F' := by
      rw [← hhU']; refine Submodule.mem_map_of_mem ?_
      rw [← neg_sub]; exact neg_mem e2
    have hx0 : t.lin⁻¹ x ∈ orth (VS D) (Xsp (lf D (X.Fu u'))) := by
      rw [← orth_map t.lin hγ1, app_inv, hY1]; exact hx
    have hy := nrat_inv_orth _ n' hn' _ hx0
    have e4 : n' (n'⁻¹ (t.lin⁻¹ x)) - n'⁻¹ (t.lin⁻¹ x) ∈ Xsp (lf D (X.Fu u')) := hn'.2.2 _ hy
    rw [app_inv] at e4
    have e4' : n x - (t'.lin * t.lin⁻¹) x ∈ Xsp t'.frame := by
      rw [← hY2, hn_eq]
      have : (t'.lin * (n'⁻¹ * t.lin⁻¹)) x - (t'.lin * t.lin⁻¹) x = t'.lin (-(t.lin⁻¹ x - n'⁻¹ (t.lin⁻¹ x))) := by
        show t'.lin (n'⁻¹ (t.lin⁻¹ x)) - t'.lin (t.lin⁻¹ x) = _
        rw [neg_sub, map_sub]
      rw [this]; exact Submodule.mem_map_of_mem (neg_mem e4)
    have e5 : g2 (n x - (t'.lin * t.lin⁻¹) x) ∈ Xsp F' := by
      have := Submodule.mem_map_of_mem (f := (g2 : (VS D).V →ₗ[D.host.E] (VS D).V)) e4'; rw [hg2Y] at this; exact this
    have e : (h * g1) x - g2 ((t'.lin * t.lin⁻¹) x) = h (g1 x - (h⁻¹ * s) (g1 x)) + g2 (n x - (t'.lin * t.lin⁻¹) x) := by
      rw [map_sub, map_sub, hms, hsg]; show h (g1 x) - _ = _; abel
    rw [e]; exact add_mem e3 e5

  have EK := lrep_map (h * g1) hKI _ _ hKX t.lam
  have EK' := lrep_map (h * g1) hKI _ _ hKY t.lam
  have E2 := lrep_map g2 hA2.1 _ _ hg2X t.lam
  have E2' := lrep_map g2 hA2.1 _ _ hg2Y t.lam
  have Eβ : ∀ y, (t'.lin * t.lin⁻¹) y ∈ Lrep t.lam t'.frame ↔ y ∈ Lrep t.lam t.frame := by
    intro y; have := lrep_map _ hβI _ _ hYY t.lam y; rwa [hβΛ] at this
  have NK := ngx_map (h * g1) _ _ _ _ hKX hKY t.lam (gS D)
  have N2 := ngx_map g2 _ _ _ _ hg2X hg2Y t.lam (gS D)

  have lo : ∀ {T : D.host.E} {P : LFlag (VS D) D.R.rS T} {Λ : LV D} {x : (VS D).V}, x ∈ Lrep Λ P → x ∈ orth (VS D) (Xsp P) :=
    fun hx => (Submodule.mem_inf.1 hx).2
  apply gdat_eq_of_corr
  · intro x hx
    rw [← app_inv (h * g1) x] at hx ⊢
    have hz := (EK _).1 hx
    exact ⟨g2 ((h * g1)⁻¹ x), (E2 _).2 hz, F1 _ (lo hz)⟩
  · intro y hy
    rw [← app_inv g2 y] at hy ⊢
    have hz := (E2 _).1 hy
    exact ⟨(h * g1) (g2⁻¹ y), (EK _).2 hz, F1 _ (lo hz)⟩
  · intro x hx
    rw [← app_inv (h * g1) x] at hx ⊢
    have hz := (EK' _).1 hx
    exact ⟨g2 ((t'.lin * t.lin⁻¹) ((h * g1)⁻¹ x)), (E2' _).2 ((Eβ _).2 hz), F2 _ (lo hz)⟩
  · intro y hy
    rw [← app_inv g2 y] at hy ⊢
    have hz := (E2' _).1 hy
    rw [← app_inv (t'.lin * t.lin⁻¹) (g2⁻¹ y)] at hz ⊢
    have hw := (Eβ _).1 hz
    exact ⟨(h * g1) ((t'.lin * t.lin⁻¹)⁻¹ (g2⁻¹ y)), (EK' _).2 hw, F2 _ (lo hw)⟩
  · intro l hl l' hl'' hd
    rw [← app_inv (h * g1) l] at hl hd ⊢
    rw [← app_inv (h * g1) l'] at hl'' hd ⊢
    have hx := (EK _).1 hl
    have hx' := (EK' _).1 hl''
    rw [← map_sub] at hd
    have hd1 := (NK _).1 hd
    have hd2 := (hio _ hx' _ hx).1 hd1
    refine ⟨g2 ((h * g1)⁻¹ l), (E2 _).2 hx, g2 ((t'.lin * t.lin⁻¹) ((h * g1)⁻¹ l')), (E2' _).2 ((Eβ _).2 hx'),
      F1 _ (lo hx), F2 _ (lo hx'), ?_⟩
    rw [← map_sub]; exact (N2 _).2 hd2
  · intro m hm0 m' hm0' hd
    rw [← app_inv g2 m] at hm0 hd ⊢
    rw [← app_inv g2 m'] at hm0' hd ⊢
    have hx := (E2 _).1 hm0
    have hz := (E2' _).1 hm0'
    rw [← app_inv (t'.lin * t.lin⁻¹) (g2⁻¹ m')] at hz hd ⊢
    have hw := (Eβ _).1 hz
    rw [← map_sub] at hd
    have hd1 := (N2 _).1 hd
    have hd2 := (hio _ hw _ hx).2 hd1
    refine ⟨(h * g1) (g2⁻¹ m), (EK _).2 hx, (h * g1) ((t'.lin * t.lin⁻¹)⁻¹ (g2⁻¹ m')), (EK' _).2 hw,
      F1 _ (lo hx), F2 _ (lo hw), ?_⟩
    rw [← map_sub]; exact (NK _).2 hd2
end GlobalTheory.KeyRel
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
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (t t' : TauC Y u u') (Λ₁ Λ₂ : LV D), TG F F' t Λ₁ → TG F F' t' Λ₂ → key t = key t' → LRel F F' Λ₁ Λ₂ := by
  first | exact @GlobalTheory.KeyRel.same_key_lrel | exact GlobalTheory.KeyRel.same_key_lrel | (intros; apply GlobalTheory.KeyRel.same_key_lrel <;> assumption)
