-- Prove2me | solution 1 for PI.HwFix.Line.hwFixedLine_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:23.607723+00:00
-- url     : https://prove2.me/submissions/7ba6572f-561e-466b-b71e-2c4cd9428c08

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
import Theorems.hex_d3.hex_b4.Thm_PI_HwFix_Line_spec_ten
import Theorems.hex_5e.hex_40.Thm_PI_HwFix_Line_spec_fixed
import Theorems.hex_91.hex_6e.Thm_PI_HwFix_Line_vanish_of
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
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
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace PI.HwFix.Line
theorem _root_.solution : HwFixedLine := by
  intro ι _ n lam v hv
  classical
  let e : ι → MvPolynomial (Fin n × Fin n) ℂ := fun τ => extremal ℂ n (lam τ)
  have hne : ∀ τ, ∃ z, eval z (e τ) ≠ 0 := by
    intro τ
    by_contra hc0
    have hc : ∀ z, eval z (e τ) = 0 := fun z => by
      by_contra h
      exact hc0 ⟨z, h⟩
    exact Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl (lam τ).natW (MvPolynomial.funext fun z => by simpa [e, extremal] using hc z)
  choose p hp using hne
  have hten : eval (fun v => p v.1 v.2) (ten e) = ∏ τ, eval (p τ) (e τ) := by
    unfold ten
    rw [map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    unfold Formalism.GradedWeylDivisibility.blockEmb
    rw [eval_rename]
    rfl
  have hten0 : eval (fun v => p v.1 v.2) (ten e) ≠ 0 := by
    rw [hten]
    exact Finset.prod_ne_zero_iff.mpr fun τ _ => hp τ
  let c : ℂ := eval (fun v => p v.1 v.2) v.1 / eval (fun v => p v.1 v.2) (ten e)
  refine ⟨c, ?_⟩
  have hQ : v.1 - c • ten e = 0 := by
    apply vanish_of e p hp
    · intro τ y
      obtain ⟨c1, h1⟩ := spec_fixed lam v hv τ y
      obtain ⟨c2, h2⟩ := spec_ten τ y e
      refine ⟨c1 - c * c2, ?_⟩
      rw [map_sub, map_smul, h1, h2, smul_smul, sub_smul]
    · rw [map_sub, MvPolynomial.smul_eval]
      simp only [c]
      rw [div_mul_cancel₀ _ hten0, sub_self]
  apply Subtype.ext
  rw [Submodule.coe_smul]
  exact sub_eq_zero.mp hQ
end PI.HwFix.Line
