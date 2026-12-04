-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.fibre_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:26:35.028433+00:00
-- url     : https://prove2.me/submissions/b6366438-28f3-42c7-8212-6dad701d9cea

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
import Theorems.hex_1f.hex_d7.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_enorm_coe
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
open Filter Topology
variable {V H Z : Type} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure V} {ν : Measure H} {f : V → Z} {ι : H → Z} {q : V → H} {U : Set V} {m : H → Measure V}
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
theorem _root_.solution {φ : V → ℂ} {χ : V → ℝ} {c : H} (h1 : Integrable φ (m c))
    (h2 : Integrable (fun X => φ X * (χ X : ℂ)) (m c)) (hχ01 : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) (ht : ∫⁻ X, ‖φ X‖ₑ * ENNReal.ofReal (1 - χ X) ∂(m c) ≤ ENNReal.ofReal ε) :
    ‖∫ X, φ X ∂(m c) - ∫ X, φ X * (χ X : ℂ) ∂(m c)‖ ≤ ε := by
  rw [← integral_sub h1 h2]
  have h3 : ‖∫ X, (φ X - φ X * (χ X : ℂ)) ∂(m c)‖ₑ ≤ ENNReal.ofReal ε := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (le_of_eq ?_) ht)
    refine lintegral_congr fun X => ?_
    have : φ X - φ X * (χ X : ℂ) = φ X * ((1 - χ X : ℝ) : ℂ) := by push_cast; ring
    rw [this, enorm_mul, enorm_coe, ← ofReal_norm_eq_enorm (1 - χ X),
      Real.norm_of_nonneg (sub_nonneg.2 (hχ01 X).2)]
  rw [← ofReal_norm_eq_enorm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hε).1 h3
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
