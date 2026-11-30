-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:14:48.314692+00:00
-- url     : https://prove2.me/submissions/3c960e0e-0692-41b4-a796-884415a7585c

import Definitions.hex_19.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferStatement
import Definitions.hex_e2.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PsWord
import Definitions.hex_50.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferA
import Definitions.hex_f0.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferB
import Definitions.hex_db.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiMLocal
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_11.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_DTauFacts
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Theorems.hex_e8.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tt_adW_neg
import Theorems.hex_9b.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tt_rWord_local
import Theorems.hex_ca.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_psM_word
import Theorems.hex_d7.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tb_hWord_phiP
import Theorems.hex_68.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tb_isUnit_of_omega
import Theorems.hex_46.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_compactSpace_KG
import Theorems.hex_6e.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_S7_op_inv_eq_adjoint
import Theorems.hex_ea.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) : TransferStatement n := by
  intro ε lam T μ _hlam hμ N D v hyp g₀ hg₀
  obtain ⟨U, hU, hpos, hconj, hword⟩ := psM_word n ε (lowK ε lam) T μ
  obtain ⟨W, k₀, hW, hg₀W, hWU, hloc⟩ := psiM_local T μ hμ U hU hpos hg₀
  have hcpt : CompactSpace (KG ε) := compactSpace_KG ε
  set x₀ := g₀⁻¹ * toMK k₀ with hx₀def
  have hx₀ : x₀ ∈ U := (hWU g₀ hg₀W).2
  have hA : ∀ i, rWord ε (D i) (PsiM T μ) g₀ (v i) =
      T.op k₀ (lWord ((D i).map Neg.neg) (psM T μ) x₀ (v i)) := fun i => by
    rw [tt_rWord_local T μ hU hW (fun D => (hword D).1) hWU hloc (D i) g₀ hg₀W hg₀]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hA i, ← map_sum]
  suffices h : ∑ i, lWord ((D i).map Neg.neg) (psM T μ) x₀ (v i) = 0 by rw [h, map_zero]
  have hopc : Continuous fun k : KG ε => T.op k := continuous_subtype_val.comp T.cont
  have hAc : Continuous fun k : KG ε => T.op k * projW T * T.op k⁻¹ :=
    (hopc.mul continuous_const).mul (hopc.comp continuous_inv)
  have hint : ∀ i, Integrable (fun k : KG ε =>
      lWord (adW ε k ((D i).map Neg.neg)) (PhiM μ) (toMK k⁻¹ * x₀ * toMK k) •
        (T.op k * projW T * T.op k⁻¹)) (muK ε) := fun i =>
    integrableOn_univ.mp ((((hword _).2.1 x₀ hx₀).smul hAc).continuousOn.integrableOn_compact isCompact_univ)
  have hint' : ∀ i ∈ (univ : Finset (Fin N)), Integrable (fun k : KG ε =>
      lWord (adW ε k ((D i).map Neg.neg)) (PhiM μ) (toMK k⁻¹ * x₀ * toMK k) •
        (T.op k * projW T * T.op k⁻¹) (v i)) (muK ε) := fun i _ =>
    integrableOn_univ.mp ((((hword _).2.1 x₀ hx₀).smul (hAc.clm_apply continuous_const)).continuousOn.integrableOn_compact
      isCompact_univ)
  have hterm : ∀ i, lWord ((D i).map Neg.neg) (psM T μ) x₀ (v i) =
      ((Module.finrank ℂ T.V : ℂ) / ((muK ε Set.univ).toReal : ℂ)) •
        ∫ k, lWord (adW ε k ((D i).map Neg.neg)) (PhiM μ) (toMK k⁻¹ * x₀ * toMK k) •
          (T.op k * projW T * T.op k⁻¹) (v i) ∂(muK ε) := by
    intro i
    rw [(hword _).2.2 x₀ hx₀, ContinuousLinearMap.smul_apply, ContinuousLinearMap.integral_apply (hint i)]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum, ← integral_finset_sum _ hint']
  have hAv : ∀ (k : KG ε) (u : T.V), (T.op k * projW T * T.op k⁻¹) u = ⟪T.op k T.w, u⟫_ℂ • T.op k T.w := by
    intro k u
    simp only [ContinuousLinearMap.mul_apply, projW, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul, op_inv_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hzero : ∀ k : KG ε, ∑ i, lWord (adW ε k ((D i).map Neg.neg)) (PhiM μ) (toMK k⁻¹ * x₀ * toMK k) •
      (T.op k * projW T * T.op k⁻¹) (v i) = 0 := by
    intro k
    have hy : toMK k⁻¹ * x₀ * toMK k ∈ OmegaSet n := hconj x₀ hx₀ k
    have hyd : IsUnit (toMK k⁻¹ * x₀ * toMK k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (tb_isUnit_of_omega hy)
    have hinv : (toMK k⁻¹ * x₀ * toMK k)⁻¹⁻¹ = toMK k⁻¹ * x₀ * toMK k :=
      Matrix.nonsing_inv_nonsing_inv _ hyd
    have hz : (toMK k⁻¹ * x₀ * toMK k)⁻¹ ∈ OmegaP n := by
      show (toMK k⁻¹ * x₀ * toMK k)⁻¹⁻¹ ∈ OmegaSet n
      rw [hinv]; exact hy
    have e : ∀ i, hWord (adW ε k (D i)) (PhiP μ) (toMK k⁻¹ * x₀ * toMK k)⁻¹ =
        lWord (adW ε k ((D i).map Neg.neg)) (PhiM μ) (toMK k⁻¹ * x₀ * toMK k) := fun i => by
      rw [tb_hWord_phiP μ _ _ hz, ← tt_adW_neg, hinv]
    have h := hyp k _ hz
    simp only [e] at h
    calc ∑ i, lWord (adW ε k ((D i).map Neg.neg)) (PhiM μ) (toMK k⁻¹ * x₀ * toMK k) •
          (T.op k * projW T * T.op k⁻¹) (v i)
        = (∑ i, ⟪T.op k T.w, v i⟫_ℂ * lWord (adW ε k ((D i).map Neg.neg)) (PhiM μ)
            (toMK k⁻¹ * x₀ * toMK k)) • T.op k T.w := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hAv, smul_smul, mul_comm]
      _ = 0 := by rw [h, zero_smul]
  simp only [hzero, integral_zero, smul_zero]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
