-- Prove2me | solution 2 for GlobalTheory.KeyRel.same_key_lrel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:05.03712+00:00
-- url     : https://prove2.me/submissions/7d0cf775-1939-4782-83a2-8886b80fce10

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
import Theorems.hex_b8.hex_bd.Thm_GlobalTheory_KeyRel_inv_app
import Theorems.hex_19.hex_55.Thm_GlobalTheory_KeyRel_xsp_map_of_tri
import Theorems.hex_7b.hex_39.Thm_GlobalTheory_KeyRel_tri_inv
import Theorems.hex_da.hex_20.Thm_GlobalTheory_KeyRel_nrat_tri
import Theorems.hex_95.hex_5d.Thm_GlobalTheory_KeyRel_app_inv
import Theorems.hex_cd.hex_76.Thm_GlobalTheory_KeyRel_frame_mapLF
import Theorems.hex_1d.hex_78.Thm_GlobalTheory_KeyRel_orth_map
import Theorems.hex_bf.hex_c0.Thm_GlobalTheory_KeyRel_nrat_inv_orth
import Theorems.hex_d8.hex_d3.Thm_GlobalTheory_KeyRel_lrep_map
import Theorems.hex_44.hex_72.Thm_GlobalTheory_KeyRel_gdat_eq_of_corr
import Theorems.hex_21.hex_44.Thm_GlobalTheory_KeyRel_ngx_map
import Theorems.hex_88.hex_4c.Thm_GlobalTheory_KeyRel_gmap_mul
import Theorems.hex_a8.hex_2e.Thm_GlobalTheory_KeyRel_gmap_one
import Theorems.hex_8b.hex_fd.Thm_P2M_GlobalTheory_KeyRel_map_mul__86d9741dc8fe
import Theorems.hex_a3.hex_d1.Thm_GlobalTheory_KeyRel_tri_comp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_0c.hex_ca.Thm_Formalism_HermitianLattices_Ext_L3_RankOne_gmap_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e6.hex_15.Thm_Formalism_L2_SG_NormCut_frame_mapLF
import Theorems.hex_e8.hex_a6.Thm_Formalism_L2_SG_Pf_Act_frame_mapLF
import Theorems.hex_e7.hex_33.Thm_Formalism_L2_SG_Pf_orth_map
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_9d.hex_4c.Thm_GlobalTheory_T_existsUnique_isometryFixingBothFrames_of_frameAdapted
import Theorems.hex_c7.hex_90.Thm_GlobalTheory_T_term_row_double_coset_eq_iff_isometries
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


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
noncomputable section
open GlobalTheory GlobalTheory.KeyRel
variable {D : D7}
namespace GlobalTheory.KeyRel
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (t t' : TauC Y u u') (Λ₁ Λ₂ : LV D), TG F F' t Λ₁ → TG F F' t' Λ₂ → key t = key t' → LRel F F' Λ₁ Λ₂ := by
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
