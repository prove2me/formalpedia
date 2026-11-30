-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.pairFiveR_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:02:59.504782+00:00
-- url     : https://prove2.me/submissions/76cc15d0-4bf1-4296-9a18-68f2433ffdcc

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Theorems.hex_47.hex_cd.Thm_LateralTheory_CohomologicalPurity_dbl_map_comp
import Theorems.hex_74.hex_78.Thm_LateralTheory_CohomologicalPurity_Hs_pullComp
import Theorems.hex_d0.hex_cc.Thm_LateralTheory_CohomologicalPurity_Hs_fgt_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (bd : LeafBd) (q : ℕ) {J : Type} [SmallCategory J] [IsFiltered J] (F : Jᵒᵖ ⥤ Arrow Spc)
    (P : Arrow Spc) (c : ∀ j, P ⟶ F.obj (op j)) (hc : ∀ j k (f : j ⟶ k), c k ≫ F.map f.op = c j)
    (hm : ∀ j, Mono (F.obj (op j)).hom) (hP : Mono P.hom) (i : ℤ) (hL : ∀ m, ContL q F P c m i)
    (hS : ∀ m, ContS q F P c m i) (m : ℤ) (j : J) (y : Ht q (F.obj (op j)).right (m + 1) i)
    (hy : pull _ (c j).right (tw q i) (m + 1) y = 0) :
    ∃ (k : J) (f : j ⟶ k), pull _ (F.map f.op).right (tw q i) (m + 1) y = 0 := by
  obtain ⟨δ, hex, hnat, -⟩ := bd
  have h0 : pull _ (c j).left (tw q i) (m + 1) (pull _ (F.obj (op j)).hom (tw q i) (m + 1) y) = 0 := by
    rw [← GlobalTheory.EtC.pull_comp, Arrow.w (c j), GlobalTheory.EtC.pull_comp, hy, map_zero]
  obtain ⟨k, f, hk⟩ := (hL (m + 1)).2 j _ h0
  have hk' : pull _ (F.obj (op k)).hom (tw q i) (m + 1) (pull _ (F.map f.op).right (tw q i) (m + 1) y) = 0 := by
    rw [← GlobalTheory.EtC.pull_comp, ← Arrow.w (F.map f.op), GlobalTheory.EtC.pull_comp, hk]
  obtain ⟨s, hs⟩ := ((hex q _ (hm k) (m + 1) i).1 _).mp hk'
  have hv : Hs.fgt q P (m + 1) i (Hs.pull q (c k) _ _ s) = 0 := by
    rw [Hs.fgt_pull, hs, ← GlobalTheory.EtC.pull_comp, ← Arrow.comp_right, hc, hy]
  obtain ⟨u, hu⟩ := ((hex q P hP m i).2.2 _).mp hv
  obtain ⟨l, a, ha⟩ := (hL m).1 u
  rw [← ha, ← hnat q _ _ (c l) hP (hm l)] at hu
  obtain ⟨M, g1, g2, -⟩ := IsFilteredOrEmpty.cocone_objs k l
  have hd : Hs.pull q (c M) _ _ (Hs.pull q (F.map g1.op) _ _ s - Hs.pull q (F.map g2.op) _ _ (δ q _ m i a)) = 0 := by
    rw [map_sub, ← Hs.pullComp, ← Hs.pullComp, hc, hc, hu, sub_self]
  obtain ⟨p, h, hp⟩ := (hS (m + 1)).2 M _ hd
  rw [map_sub, sub_eq_zero] at hp
  have hp' : Hs.pull q (F.map (g1 ≫ h).op) _ _ s = δ q _ m i (pull _ (F.map (g2 ≫ h).op).left (tw q i) m a) := by
    rw [op_comp, F.map_comp, Hs.pullComp, hp, ← Hs.pullComp, ← F.map_comp, ← op_comp, hnat q _ _ _ (hm p) (hm l)]
  refine ⟨p, f ≫ g1 ≫ h, ?_⟩
  have e : F.map (f ≫ g1 ≫ h).op = F.map (g1 ≫ h).op ≫ F.map f.op := by rw [op_comp, F.map_comp]
  rw [e, Arrow.comp_right, GlobalTheory.EtC.pull_comp, ← hs, ← Hs.fgt_pull, hp']
  exact ((hex q _ (hm p) m i).2.2 _).mpr ⟨_, rfl⟩
end LateralTheory.CohomologicalPurity
