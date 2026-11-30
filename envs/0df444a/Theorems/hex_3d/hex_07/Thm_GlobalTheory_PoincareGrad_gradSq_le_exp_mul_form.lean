-- Prove2me | Theorems.hex_3d.hex_07.Thm_GlobalTheory_PoincareGrad_gradSq_le_exp_mul_form
-- name    : GlobalTheory.PoincareGrad.gradSq_le_exp_mul_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:10:56.888208+00:00
-- url     : https://prove2.me/theorems/3d07e265-ed67-5d86-b01a-73e38540151d
-- title:
--   Poincare Grad: grad Sq le exp mul form
-- statement:
--   The Poincare Grad construction uses the grad Sq le exp mul form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradientBoundaryPotentialBound.lean#L11-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradientBoundaryPotentialBound.lean#L11-L97

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_21.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotentialStatement
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_30.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSectionSqSmoothStatement
import Definitions.hex_03.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentityStatement
import Definitions.hex_f4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNormLocalFormulaStatement
import Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff

theorem GlobalTheory.PoincareGrad.gradSq_le_exp_mul_form : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsPotential A K → IsPosPot A K → IsBoundary A L s D → ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → ∀ w, gradSqAt ψ (rComp L s i) z w ≤ C * Real.exp (rComp L s i (ψ.symm z)) * formAt ψ K z w := by sorry
