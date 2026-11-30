-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_cechD_45f26d5bbe96
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:25:48.986411+00:00
-- url     : https://prove2.me/submissions/1213cffd-d0a2-43be-9a39-d0e44c8b2e6b

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_15.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_liftOfLE_mk_86e1a4ddda3a
import Theorems.hex_15.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_congr_d5bce3c2f1d6
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_18.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_apply_4542976a6260
import Theorems.hex_40.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mk_005246ee0b4a
import Theorems.hex_6e.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellMon_mono_f8d3d71db184
import Theorems.hex_ce.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellRes_of_le_da3efbb3ed84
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)] (y : (Σ k, ι k) → Ω) (p : ℕ)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution (n : ℕ) (w : KH.CechC ℤ ι (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ) n) :
    redCoch y p (n + 1) (KH.cechD ℤ ι _ n w) = KH.cechD (ZMod p) ι _ n (redCoch y p n w) := by
  funext I
  simp only [redCoch_apply, KH.cechD, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have hJ : ∀ l, Function.update I.1 k ((I.1 k).erase i) l ⊆ I.1 l := by
      intro l
      by_cases hl : l = k
      · subst hl
        rw [Function.update_self]
        exact Finset.erase_subset _ _
      · rw [Function.update_of_ne hl]
    show redLoc y p I.1 (KH.faceSign I.1 k i • KH.cellRes ℤ (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ)
        (Function.update I.1 k ((I.1 k).erase i)) I.1 (w ⟨_, h⟩)) =
      KH.faceSign I.1 k i • KH.cellRes (ZMod p) (MRingOver (ZMod p) ι ⧸ GenOnFibres.idealOver y (ZMod p))
        (Function.update I.1 k ((I.1 k).erase i)) I.1 (redLoc y p _ (w ⟨_, h⟩))
    rw [map_zsmul, GenOnFibres.cellRes_of_le (GenOnFibres.cellMon_mono hJ),
      GenOnFibres.cellRes_of_le (GenOnFibres.cellMon_mono hJ)]
    congr 1
    induction w ⟨_, h⟩ using LocalizedModule.induction_on with
    | h m t => rw [liftOfLE_mk, redLoc_mk, redLoc_mk, liftOfLE_mk]
  · exact map_zero _
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
