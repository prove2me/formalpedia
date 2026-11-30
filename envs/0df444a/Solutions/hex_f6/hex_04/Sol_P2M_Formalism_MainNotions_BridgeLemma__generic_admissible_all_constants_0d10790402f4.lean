-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_all_constants_0d10790402f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:00:52.809045+00:00
-- url     : https://prove2.me/submissions/f88f7304-9e91-4bb2-ac31-9c7868933fe6

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
import Theorems.hex_0f.hex_67.Thm_P2M_Formalism_MainNotions_BridgeLemma__stSW_of_37d987dc3fb3
import Theorems.hex_98.hex_e2.Thm_P2M_Formalism_MainNotions_BridgeLemma__class_weight_le_pow_345ebf08b9c5
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_5c.hex_ff.Thm_P2M_Formalism_MainNotions_BridgeLemma__scale_pow_le_gram_height_69c1b56b90a1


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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hCl : 1 ≤ sCl Fm) (Cg cb Cu cT CT C0 A : ℝ)
    (hE : ∀ x (i : Fm.Ix x) u u', SameTermEquivalence (Fm.D x i) u u')
    (h23 : PositionCountFamilyGeneric Fm Cg cb Cu cT CT C0 A) (hS : SublatticeMeanFamily Fm Cg cb Cu cT CT C0 A)
    (hG : GenericThetaWeakFamily Fm Cg cb Cu cT CT C0 A) :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, OwnEv Fm fun C' Cl x i => ∀ u u',
      VanishingOnXAndXPlusMass.adm7 (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A C := by
  obtain ⟨C1, H1⟩ := h23
  obtain ⟨C2, H2⟩ := hG
  refine ⟨max (max C1 C2) (max (max 1 (52 + 6 * A)) (max CT (10 + |Cg|))), fun C hC => ?_⟩
  have hC1 : C1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC
  have hC2 : C2 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC
  have hC3 : 1 ≤ C := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hC
  have hC4 : 52 + 6 * A ≤ C := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hC
  have hC5 : CT ≤ C := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hC
  have hC6 : 10 + |Cg| ≤ C := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hC
  have hC7 : 10 ≤ C := by linarith [abs_nonneg Cg]
  obtain ⟨x0, H⟩ := ((H1 C hC1).and hS).and (H2 C hC2)
  refine ⟨x0, fun x hx i u u' => ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := H x hx i
  intro hH
  refine stSW_of _ _ u u' hC4 (by nlinarith) (fun Z => ?_) (hE x i u u') (a u u') (b u u') (c u u') hH
  exact (class_weight_le_pow _ _ hH.1 hCl).trans (scale_pow_le_gram_height _ _ (by nlinarith) Z)
end Formalism.MainNotions.BridgeLemma₂
