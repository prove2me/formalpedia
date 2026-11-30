-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_edge_cefe3d240335
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:20.494111+00:00
-- url     : https://prove2.me/submissions/db3c9b9d-dc2e-45e1-aaa2-a5f9811218fd

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_27.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_face_3a289bdf1967
import Theorems.hex_ff.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_single_4159c6c535dd
import Theorems.hex_88.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_pt_update_d3bca945ddf9
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution (f : Cell K ι 0 → V) (a : ∀ k, ι k) (k : K) (u v : ι k) (h : u < v) :
    constD K ι V 0 f (edge a k u v h.ne) = f (pt (Function.update a k v)) - f (pt (Function.update a k u)) := by
  have hE : ∀ l, l ≠ k → (edge a k u v h.ne).1 l = {a l} := fun l hl => by simp [edge, Function.update_of_ne hl]
  have hEk : (edge a k u v h.ne).1 k = {u, v} := by simp [edge]
  have hpre : ∑ l ∈ Finset.univ.filter (· < k), (((edge a k u v h.ne).1 l).card - 1) = 0 :=
    Finset.sum_eq_zero fun l hl => by rw [hE l (ne_of_lt (Finset.mem_filter.mp hl).2)]; simp
  simp only [constD]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_congr hEk (fun _ _ => rfl), Finset.sum_pair h.ne,
      term_face _ _ _ _ (pt (Function.update a k v)), term_face _ _ _ _ (pt (Function.update a k u))]
    · simp [faceSign, hpre, hEk, Finset.filter_insert, Finset.filter_singleton, h, not_lt_of_gt h]
      abel
    all_goals
      rw [pt_update, hEk]
      simp only [edge, Function.update_idem]
      congr 1
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      have := h.ne
      grind
  · intro l _ hl
    exact Finset.sum_eq_zero fun i hi => by
      rw [hE l hl, Finset.mem_singleton] at hi
      subst hi
      exact term_single _ _ _ _ (hE l hl)
  · simp
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
