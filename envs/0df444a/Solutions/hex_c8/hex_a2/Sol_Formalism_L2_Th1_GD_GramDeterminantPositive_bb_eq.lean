-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramDeterminantPositive.bb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:50.17413+00:00
-- url     : https://prove2.me/submissions/fd910765-7995-4981-bbbd-c205068f644b

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le)
open Formalism.L2.Th1.GD.GramDeterminantPositive
open GramFrameLatticeLemmas
namespace Formalism.L2.Th1.GD.GramDeterminantPositive
theorem _root_.solution {K : Type} [Field K] {J Wt : Type} [Fintype J] [Fintype Wt] (W q : J → J → K) (D : Wt → J → K) (θ : K)
    (hQ : ∀ j k, ∑ w, D w j * D w k = W j k + θ * q j k) (X Y : J → K) :
    ∑ j, ∑ k, X j * W j k * Y k =
      ∑ w, (∑ j, X j * D w j) * (∑ k, Y k * D w k) - θ * ∑ j, ∑ k, X j * q j k * Y k := by
  have hW : ∀ j k, W j k = ∑ w, D w j * D w k - θ * q j k := fun j k => by rw [hQ]; ring
  have e1 : ∑ j, ∑ k, X j * (∑ w, D w j * D w k) * Y k =
      ∑ w, (∑ j, X j * D w j) * (∑ k, Y k * D w k) := by
    have r1 : ∀ w, (∑ j, X j * D w j) * (∑ k, Y k * D w k) =
        ∑ j, ∑ k, X j * D w j * (Y k * D w k) := fun w => by rw [Finset.sum_mul_sum]
    have l1 : ∀ j k, X j * (∑ w, D w j * D w k) * Y k = ∑ w, X j * D w j * (Y k * D w k) :=
      fun j k => by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ => by ring
    simp only [r1, l1]
    exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
  simp only [hW, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [e1]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
end Formalism.L2.Th1.GD.GramDeterminantPositive
