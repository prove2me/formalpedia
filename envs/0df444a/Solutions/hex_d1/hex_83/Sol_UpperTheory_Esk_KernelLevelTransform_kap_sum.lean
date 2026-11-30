-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.kap_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:40:58.65824+00:00
-- url     : https://prove2.me/submissions/4029dfa2-2502-41f7-b9fe-aabc1e05348c

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_85.hex_f1.Thm_UpperTheory_Esk_KernelLevelTransform_smulX_out
import Theorems.hex_dd.hex_36.Thm_UpperTheory_Esk_KernelLevelTransform_Kap_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hD : D.Ax) (hC : B1c) (hS : KapSum) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (y : D.Y) :
    ∃ C : ℝ, ∀ (ω' : D.Om) (z : X I),
      Summable ({δ : PG F | δ • y.1 = ω'}.indicator fun δ => Kap k z (D.act δ.out y.2)) ∧
      ∑' δ, {δ : PG F | δ • y.1 = ω'}.indicator (fun δ => Kap k z (D.act δ.out y.2)) δ ≤ C := by
  obtain ⟨c₀, hc₀, hm⟩ := hD.mink
  obtain ⟨s, hs, hsy⟩ := hm y.2 (D.rep y.1)
  obtain ⟨C, hC'⟩ := hS F I Gf D hD k hk c₀ hc₀
  refine ⟨max (C * (1 + D.HtY s y)) 0, fun ω' z => ?_⟩
  have hb := hC' y s hs hsy ω' z
  simp only [smulX_out] at hb
  set f : PG F → ℝ := fun δ => Kap k z (D.act δ.out y.2) with hfdef
  have hf : ∀ δ, 0 ≤ f δ := fun δ => Kap_nonneg hC k _ _
  have hne : ∑' γ : {γ : PG F // γ • y.1 = ω'}, ENNReal.ofReal (f γ.1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hsum : Summable fun γ : {γ : PG F // γ • y.1 = ω'} => f γ.1 := by
    have := ENNReal.summable_toReal hne
    simpa [ENNReal.toReal_ofReal (hf _)] using this
  have hsum' : Summable ({δ : PG F | δ • y.1 = ω'}.indicator f) :=
    (summable_subtype_iff_indicator (s := {δ : PG F | δ • y.1 = ω'})).mp hsum
  refine ⟨hsum', ?_⟩
  rw [← tsum_subtype]
  have h2 := ENNReal.ofReal_tsum_of_nonneg (fun γ : {γ : PG F // γ • y.1 = ω'} => hf γ.1) hsum
  have h3 : ENNReal.ofReal (∑' γ : {γ : PG F // γ • y.1 = ω'}, f γ.1) ≤ ENNReal.ofReal (max (C * (1 + D.HtY s y)) 0) := by
    rw [h2]
    exact hb.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 h3
end UpperTheory.Esk.KernelLevelTransform
