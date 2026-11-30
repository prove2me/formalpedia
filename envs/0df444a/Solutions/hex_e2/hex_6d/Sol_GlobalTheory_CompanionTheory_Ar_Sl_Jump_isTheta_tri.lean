-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Jump.isTheta_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:22:28.194306+00:00
-- url     : https://prove2.me/submissions/f39acdc0-feab-44de-895e-8e4472a91248

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_38.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelThreeSeparatesTangents
import Definitions.hex_c9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBound
import Theorems.hex_6b.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_herm_tri
import Theorems.hex_a4.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_IsTheta_mul
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Jump
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open Filter Topology
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
namespace GlobalTheory.CompanionTheory.Ar.Sl.Jump
theorem _root_.solution {θ : (Fin g → ℂ) → ℂ} (h : a.IsTheta 1 θ) (p q : Fin g → ℂ) : a.IsTheta 3 (tri θ p q) := by
  have hd := h.1
  refine ⟨?_, fun l w => ?_⟩
  · unfold tri
    exact ((hd.comp (differentiable_id.add_const p)).mul (hd.comp (differentiable_id.add_const q))).mul
      (hd.comp ((differentiable_id.sub_const p).sub_const q))
  · have e1 : w + (l : Fin g → ℂ) + p = (w + p) + l := by abel
    have e2 : w + (l : Fin g → ℂ) + q = (w + q) + l := by abel
    have e3 : w + (l : Fin g → ℂ) - p - q = (w - p - q) + l := by abel
    simp only [tri]
    rw [e1, e2, e3, h.2 l (w + p), h.2 l (w + q), h.2 l (w - p - q)]
    have hE : Complex.exp (Real.pi * a.herm (w + p) l + Real.pi / 2 * a.herm l l) *
        Complex.exp (Real.pi * a.herm (w + q) l + Real.pi / 2 * a.herm l l) *
        Complex.exp (Real.pi * a.herm (w - p - q) l + Real.pi / 2 * a.herm l l) =
        Complex.exp (Real.pi * a.herm w l + Real.pi / 2 * a.herm l l) ^ 3 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      linear_combination (Real.pi : ℂ) * herm_tri a w p q l
    simp only [pow_one, mul_pow]
    linear_combination (a.χ l ^ 3 * θ (w + p) * θ (w + q) * θ (w - p - q)) * hE
end GlobalTheory.CompanionTheory.Ar.Sl.Jump
