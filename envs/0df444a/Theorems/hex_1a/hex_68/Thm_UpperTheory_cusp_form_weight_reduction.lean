-- Prove2me | Theorems.hex_1a.hex_68.Thm_UpperTheory_cusp_form_weight_reduction
-- name    : UpperTheory.cusp_form_weight_reduction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:43.928976+00:00
-- url     : https://prove2.me/theorems/1a686446-192e-5eb3-bffb-55945e97ea55
-- title:
--   Upper Theory: cusp form weight reduction
-- statement:
--   The Upper Theory construction uses the cusp form weight reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CuspFormWeightReduction.lean#L79-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CuspFormWeightReduction.lean#L79-L128

import Mathlib
import Definitions.hex_8a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightInvertiblePair
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_cf.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_CuspFormWeightReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi

theorem UpperTheory.cusp_form_weight_reduction :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r), GlobalTheory.FlatAnyLevel.NeatUnf U → ∀ (Z : Comp Xo c) (la : GlobalTheory.AllWt.Weight Dw) (w : Rul Xo c), w ∈ cuspOn U Z (wtOf Dw la 0) → w ≠ 0 → ∃ (G₀ : WTZ E) (h : Rul Xo c), h ∈ cuspOn U Z G₀ ∧ h ≠ 0 ∧ ∀ σ : c.F →+* ℂ, GoodEmb c σ → ∀ P ∈ holSub (U σ).X (modelWt (U σ) (wtOf Dw la 0)), (∀ k y, (⟨k, y⟩ : Σ k, Frame ((U σ).X k).Ψ r) ∉ framesOn (U σ) Z → P k y = 0) → P * rdU (U σ) h ∈ Submodule.span ℂ (rdU (U σ) '' (cuspOn U Z (wtOf Dw la 0 + G₀) : Set (Rul Xo c))) := by sorry
