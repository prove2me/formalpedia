-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.apply_at_zero_eq_jet_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:12:48.60014+00:00
-- url     : https://prove2.me/submissions/1e65ae87-9a37-4637-a3c4-77ef520e347d

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_ab.hex_22.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_subst_pr_eq_rename
import Theorems.hex_38.hex_43.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_applyAt0_eq_sum
import Theorems.hex_ea.hex_db.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jet_map_monomial
import Theorems.hex_90.hex_c3.Thm_Formalism_DworkPowerSeriesWeights_OrbMul_jetPairPoly_add_left
import Theorems.hex_b9.hex_79.Thm_Formalism_DworkPowerSeriesWeights_OrbMul_jetPairPoly_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution (Th : MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[l])
    (P : MvPolynomial (product_zeroth_first_parts.XZ (ZMod 1) N0 N1) ℤ) :
    product_zeroth_first_parts.applyAt0 N0 N1 l Th P = jetPairPoly (psi1 N0 N1 l P)
      (MvPowerSeries.subst (fun w : V1 N0 N1 => (MvPowerSeries.X w.2 : MvPowerSeries (Fin N0 × Fin N1) ℂ_[l])) Th) := by
  classical
  rw [subst_pr_eq_rename]
  refine MvPolynomial.induction_on' P (fun μ c => ?_) (fun p q hp hq => ?_)
  · rw [applyAt0_eq_sum N0 N1 l Th _ {μ} MvPolynomial.support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl, jet_map_monomial, OrbMul.jetPairPoly_monomial,
      mul_comm (MvPolynomial.monomial _ (c : ℂ_[l])), MvPolynomial.C_mul_monomial,
      MvPowerSeries.coeff_embDomain_rename]
    congr 1
    rw [DworkPowerSeriesWeights.mfact, Finsupp.prod_embDomain, Nat.cast_finsuppProd]
    ring
  · rw [map_add, OrbMul.jetPairPoly_add_left, ← hp, ← hq,
      applyAt0_eq_sum N0 N1 l Th (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
      applyAt0_eq_sum N0 N1 l Th p (p.support ∪ q.support) Finset.subset_union_left,
      applyAt0_eq_sum N0 N1 l Th q (p.support ∪ q.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_add, Int.cast_add, add_mul, add_mul, map_add]
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
