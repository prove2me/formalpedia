-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sqChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:37:51.737639+00:00
-- url     : https://prove2.me/submissions/e56eab80-b04e-4406-bc74-aaad5008196c

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_80.hex_6b.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqCharA
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Theorems.hex_19.hex_87.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sq_gt_shift
import Theorems.hex_54.hex_f1.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sq_ss_sum
import Theorems.hex_e6.hex_48.Thm_Formalism_GradedWeylDivisibility_rowActDiagWeight
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution : SqCharStatement := by
  intro N lam g t hg
  classical
  have hdet : (g : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  have ht : ∀ a, t a ≠ 0 := by
    intro a h
    rw [hg, Matrix.det_diagonal] at hdet
    exact hdet (Finset.prod_eq_zero (mem_univ a) h)
  obtain ⟨b, ⟨hli, hspan, hhom⟩, -⟩ := Formalism.GradedWeylDivisibility.sSBasis ℂ N N lam.natW
  have : Fintype ↥(Formalism.GradedWeylDivisibility.ssIdx N N lam.natW) := (Formalism.GradedWeylDivisibility.sSIdxFinite N N lam.natW).fintype
  let B : Module.Basis ↥(Formalism.GradedWeylDivisibility.ssIdx N N lam.natW) ℂ (Formalism.BasicNotions.nablaSq ℂ N lam) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have hB : ∀ m, (B m : MvPolynomial (Fin N × Fin N) ℂ) = b m := by
    intro m
    simp only [B, Module.Basis.map_apply, Module.Basis.span_apply]
    rfl
  let c : ℂ := Formalism.BasicNotions.detPow ℂ N g lam.detShift
  let w : ↥(Formalism.GradedWeylDivisibility.ssIdx N N lam.natW) → ℂ := fun m => ∏ a, t a ^ Formalism.GradedWeylDivisibility.rowWt m.1 a
  let f : Formalism.BasicNotions.nablaSq ℂ N lam →ₗ[ℂ] Formalism.BasicNotions.nablaSq ℂ N lam := B.constr ℂ (fun m => (c * w m) • B m)
  have hact : ∀ x : MvPolynomial (Fin N × Fin N) ℂ,
      Formalism.BasicNotions.sqAct ℂ N lam g x = c • Formalism.GradedWeylDivisibility.rowAct ℂ (Matrix.diagonal t) x := by
    intro x
    simp only [Formalism.BasicNotions.sqAct, hg, Matrix.diagonal_transpose, c]
  refine ⟨f, ?_, ?_⟩
  · have hL : (Formalism.BasicNotions.nablaSq ℂ N lam).subtype ∘ₗ f =
        (c • (Formalism.GradedWeylDivisibility.rowAct ℂ (n := N) (Matrix.diagonal t)).toLinearMap) ∘ₗ
          (Formalism.BasicNotions.nablaSq ℂ N lam).subtype := by
      refine B.ext fun m => ?_
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, f, Module.Basis.constr_basis,
        LinearMap.smul_apply, AlgHom.toLinearMap_apply, hB]
      rw [Submodule.coe_smul, hB, Formalism.GradedWeylDivisibility.rowActDiagWeight ℂ N N t (Formalism.GradedWeylDivisibility.rowWt m.1) (b m) (hhom m),
        smul_smul]
    intro x
    rw [hact]
    exact LinearMap.congr_fun hL x
  · rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
    have hdiag : ∀ m, Matrix.diag (LinearMap.toMatrix B B f) m = c * w m := by
      intro m
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.constr_basis, map_smul,
        Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    simp only [hdiag, ← Finset.mul_sum]
    rw [sq_ss_sum N lam.natW t]
    have hw : lam.w = fun i => ((lam.natW i : ℕ) : ℤ) + lam.detShift := by
      funext i
      have hle : lam.detShift ≤ lam.w i := by
        have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        unfold Formalism.BasicNotions.DomWeight.detShift
        rw [dif_pos hN]
        exact lam.anti (by rw [Fin.le_iff_val_le_val]; dsimp only; omega)
      simp only [Formalism.BasicNotions.DomWeight.natW]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    rw [hw, sq_gt_shift N _ _ t ht]
    congr 1
    simp only [c, Formalism.BasicNotions.detPow, Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply,
      hg, Matrix.det_diagonal]
end ReciprocityTheory.ChartRestriction.TR.Weyl
