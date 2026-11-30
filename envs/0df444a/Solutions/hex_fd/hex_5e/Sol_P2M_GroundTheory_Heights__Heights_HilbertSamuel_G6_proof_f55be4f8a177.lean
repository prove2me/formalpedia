-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_G6_proof_f55be4f8a177
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:47.228132+00:00
-- url     : https://prove2.me/submissions/bcec6819-0716-4a6e-91da-b028642d20ab

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Theorems.hex_8a.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_exists_coord_ne_zero_3d5ffb061113
import Theorems.hex_f4.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_secM_le_chartLat_16b9bdf02758
import Theorems.hex_3e.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_mono_lattice_46151ba44afa
import Theorems.hex_f2.hex_91.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_nonneg_89a336e224b2
import Theorems.hex_8f.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_liminf_le_limsup_of_le_cf5c6937eaf9
import Theorems.hex_c3.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_norm_count_bounded_1678d8a01760
import Theorems.hex_c1.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_semipositiveH_of_rel_dd04b1cefc6d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_4b.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G6_statementB_of_G6Prime_36f9f0512347
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open NormCountBounded
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace G6
theorem _root_.solution (hA : ArithmeticVolumeResolution.Statement) (hRE : ResExistsStatement) (hRB : ResBridgeStatement)
    (hP : PackingStatement) (hC : BirationalCoordinates.Statement) (hG : ArithmeticVolumeBig.Statement) :
    G6.Statement := by
  refine ⟨?_, G6.statementB_of_G6Prime hG⟩
  intro D Ω _ _ κ _ x m II hII hg
  have harx : IsArithVar (mCoordIdeal (ι := GlobalTheory κ) x) (D + 1) := by
    rw [← coordIdeal_eq_mCoordIdeal]
    exact hg.arith
  obtain ⟨c, hc⟩ := exists_coord_ne_zero harx
  obtain ⟨Ω', _, _, x', hI, hbir, hcount⟩ := hC Ω κ x c hc
  obtain ⟨P0, hP0, hsemi⟩ := hg.semipos
  rw [coordIdeal_eq_mCoordIdeal, ← hI] at hP0 hsemi
  have har' : IsArithVar (mCoordIdeal (ι := GlobalTheory κ) x') (D + 1) := hI ▸ harx
  have hsm : IsSmoothHerm (HermLine.ofCone m) := hsemi.1
  have key := hA hRE hRB κ Ω' (fun i => x' ⟨(), i⟩) D (HermLine.ofCone m) II hg.one_le hII rfl har' hbir
    (semipositiveH_of_rel hP0 hsemi) (fun z => hg.conjInv z)
  have hpack := hP Unit (GlobalTheory κ) Ω' x' D (HermLine.ofCone m) (chartLat (ι := GlobalTheory κ) x' (HermLine.ofCone m).a)
    har' hbir hsm (fun τ s hs c hc => isIntegral_algebraMap (x := (⟨_, hs c hc⟩ : chartRingZ (ι := GlobalTheory κ) x' c)))
  obtain ⟨C, hCb⟩ := hpack.2
  have htop : top II x m D = II Unit (GlobalTheory κ) (mCoordIdeal (ι := GlobalTheory κ) x') (D + 1)
      (fun _ => HermLine.ofCone m) := by
    change II Unit (GlobalTheory κ) (coordIdeal ℤ x) (D + 1) (fun _ => HermLine.ofCone m) = _
    rw [coordIdeal_eq_mCoordIdeal, hI]
  have hvol : arVolP (IsSmallH (mCoordIdeal (ι := GlobalTheory κ) x) x (HermLine.ofCone m))
        (chartLat (ι := GlobalTheory κ) x (HermLine.ofCone m).a) 1 D =
      limsup (fun τ : ℕ => smallSectionCount (IsSmallH (mCoordIdeal (ι := GlobalTheory κ) x') x' (HermLine.ofCone m))
        (chartLat (ι := GlobalTheory κ) x' (HermLine.ofCone m).a) τ / ((τ : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)))
        atTop := by
    simp only [arVolP, one_mul, hcount]
  rw [htop, hvol]
  refine key.trans (liminf_le_limsup_of_le (fun τ => div_nonneg (smallSectionCount_nonneg _ _ _) (by positivity))
    (fun τ => div_le_div_of_nonneg_right (smallSectionCount_mono_lattice (secM_le_chartLat x' τ) (hpack.1 τ)) (by positivity))
    (norm_count_bounded D hCb))
end G6
end GroundTheory.Heights₂.Heights.HilbertSamuel
