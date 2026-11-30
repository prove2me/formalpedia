-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cechD_mul_restrict0_cd5cb46dc645
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:42:26.87684+00:00
-- url     : https://prove2.me/submissions/eff17ab8-c142-4a00-b7f5-4945a8145bba

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_cc.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_restrict0_face_6529ea5b881f
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_17.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mul_b7512eab2e06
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
theorem _root_.solution {V : Ideal (MRingOver S ι)} {z : KH.CechC S ι (MRingOver S ι ⧸ V) 0}
    (hz : KH.cechD S ι (MRingOver S ι ⧸ V) 0 z = 0) {n : ℕ} (ψ : KH.CechC S ι (MRingOver S ι ⧸ V) n) :
    KH.cechD S ι (MRingOver S ι ⧸ V) n (fun I => restrict0 z I * ψ I) =
      fun I => restrict0 z I * KH.cechD S ι (MRingOver S ι ⧸ V) n ψ I := by
  funext I
  simp only [KH.cechD, LinearMap.pi_apply, LinearMap.sum_apply]
  have hms : ∀ {κ : Type} (s : Finset κ) (r : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V))
      (g : κ → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)), r * ∑ k ∈ s, g k = ∑ k ∈ s, r * g k :=
    fun s r g => Finset.mul_sum s g r
  rw [hms]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hms]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · change KH.faceSign I.1 k i • KH.cellRes S _ _ I.1 (restrict0 z ⟨_, h⟩ * ψ ⟨_, h⟩) =
      restrict0 z I * (KH.faceSign I.1 k i • KH.cellRes S _ _ I.1 (ψ ⟨_, h⟩))
    rw [cellRes_mul, cellRes_restrict0_face hz I k i h]
    have alg : ∀ {A : Type} [CommRing A] (m : ℤ) (a b : A), m • (a * b) = a * (m • b) := by
      intros; simp only [zsmul_eq_mul]; ring
    exact alg (A := LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) _ _ _
  · exact (mul_zero (restrict0 z I)).symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
