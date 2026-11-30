-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_log_det_gramVec_sum_2e514be13812
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:15:15.662623+00:00
-- url     : https://prove2.me/submissions/662a1025-16c0-4bc3-a23b-5d4bc54955dd

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Theorems.hex_7e.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_det_gramVec_sum_3539d07d5851
import Theorems.hex_2e.hex_07.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_mulVec_colMat_injective_19db8809ec31
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {k : ℕ}
variable {ρ m : Type} [Fintype ρ] [Fintype m]
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution [DecidableEq ρ] [DecidableEq m] (v : ρ → Fin k → ℂ) (u : m → Fin k → ℂ) (h : LinearIndependent ℂ (Sum.elim v u)) :
    0 < (gramVec v).det.re ∧
      Real.log (gramVec (Sum.elim v u)).det.re =
        Real.log (gramVec v).det.re + Real.log (quotGram v u).det.re := by
  have hP : (gramVec (Sum.elim v u)).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self _ (mulVec_colMat_injective h)
  have hv' : LinearIndependent ℂ v := by simpa using h.comp Sum.inl Sum.inl_injective
  have hA : (gramVec v).PosDef := Matrix.PosDef.conjTranspose_mul_self _ (mulVec_colMat_injective hv')
  have hQ : (quotGram v u).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hdA := hA.det_pos
  have hdQ := hQ.det_nonneg
  have hdP := hP.det_pos
  rw [det_gramVec_sum v u (isUnit_iff_ne_zero.2 hdA.ne')] at hdP ⊢
  obtain ⟨a1, a2⟩ := Complex.pos_iff.1 hdA
  obtain ⟨q1, q2⟩ := Complex.nonneg_iff.1 hdQ
  obtain ⟨p1, -⟩ := Complex.pos_iff.1 hdP
  rw [Complex.mul_re, ← a2, ← q2, zero_mul, sub_zero] at p1 ⊢
  have hq : 0 < (quotGram v u).det.re := by
    rcases q1.lt_or_eq with hq | hq
    · exact hq
    · rw [← hq, mul_zero] at p1
      exact absurd p1 (lt_irrefl 0)
  exact ⟨a1, Real.log_mul a1.ne' hq.ne'⟩
end GroundTheory.Heights₂.Heights.NineStatements
