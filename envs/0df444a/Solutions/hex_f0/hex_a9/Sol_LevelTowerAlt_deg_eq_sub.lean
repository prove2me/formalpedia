-- Prove2me | solution 1 for LevelTowerAlt.deg_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:40:19.725256+00:00
-- url     : https://prove2.me/submissions/e210758c-968d-4439-b779-15c906768ecd

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RatProductFormulaStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMapStatement
import Definitions.hex_9b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogIdealEqLogAbsNormStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_02.hex_ef.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCoordLattice
import Theorems.hex_bd.hex_b9.Thm_LevelTowerAlt_finite_finSum
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_c2.Thm_GlobalTheory_T_logNorms_ext_degree_adelic
import Theorems.hex_7b.hex_13.Thm_GlobalTheory_T_log_norms_of_nonzero_adelic
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_T_product_formula_log_norms
import Theorems.hex_4d.hex_90.Thm_PositivityTheory_Xgf_logNorms_ext_degree_adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GroundTheory.Heights₂.Heights
namespace LevelTowerAlt
theorem _root_.solution {k L L' : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Field L'] [NumberField L']
    (β : k →+* L') (e : L →+* L') (N : Fl.LogNorms k) (N₁ N₂ : Fl.LogNorms L) (a : L') (ha : a ≠ 0)
    (hN : N.IsAdelic) (h₁ : N₁.IsAdelic) (h₂ : N₂.IsAdelic)
    (hinf : ∀ s : L' →+* ℂ, N.inf (s.comp β) = Real.log ‖s a‖ + N₁.inf (s.comp e) - N₂.inf (s.comp e))
    (hfin : ∀ (p : Nat.Primes) (j : L' →+* ℂ_[p]),
      N.fin p (j.comp β) = Real.log ‖j a‖ + N₁.fin p (j.comp e) - N₂.fin p (j.comp e)) :
    N.deg = N₁.deg - N₂.deg := by
  obtain ⟨hd, _⟩ := GlobalTheory.T.logNorms_ext_degree_adelic k L' β N
  obtain ⟨hd₁, ha₁⟩ := GlobalTheory.T.logNorms_ext_degree_adelic L L' e N₁
  obtain ⟨hd₂, ha₂⟩ := GlobalTheory.T.logNorms_ext_degree_adelic L L' e N₂
  obtain ⟨_, hpf⟩ := GlobalTheory.T.product_formula_log_norms L' a ha
  have f0 := finite_finSum (GlobalTheory.T.log_norms_of_nonzero_adelic L' a ha)
  have f1 := finite_finSum (ha₁.2 h₁)
  have f2 := finite_finSum (ha₂.2 h₂)
  rw [← hd, ← hd₁, ← hd₂]
  have hs : (LogNorms.ext β N).finSum = fun p => (LogNorms.ofElt a).finSum p +
      (LogNorms.ext e N₁).finSum p - (LogNorms.ext e N₂).finSum p := by
    funext p
    simp only [LogNorms.finSum, LogNorms.ext, LogNorms.ofElt, hfin, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hfs : ∑ᶠ p, (LogNorms.ext β N).finSum p = ∑ᶠ p, (LogNorms.ofElt a).finSum p +
      ∑ᶠ p, (LogNorms.ext e N₁).finSum p - ∑ᶠ p, (LogNorms.ext e N₂).finSum p := by
    rw [hs, finsum_sub_distrib ((f0.union f1).subset (Function.support_add _ _)) f2,
      finsum_add_distrib f0 f1]
  have hi : ∑ s, (LogNorms.ext β N).inf s = ∑ s : L' →+* ℂ, Real.log ‖s a‖ +
      ∑ s, (LogNorms.ext e N₁).inf s - ∑ s, (LogNorms.ext e N₂).inf s := by
    simp only [LogNorms.ext, hinf, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold LogNorms.deg
  rw [hi, hfs, ← sub_div]
  congr 1
  linarith [hpf]
end LevelTowerAlt
