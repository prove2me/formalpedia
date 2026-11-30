-- Prove2me | Theorems.hex_26.hex_6c.Thm_GlobalTheory_Mean4O_Cauchy_top_sub_le
-- name    : GlobalTheory.Mean4O.Cauchy.top_sub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:45:39.173549+00:00
-- url     : https://prove2.me/theorems/266ce929-db77-5970-9c09-d7c989e009fc
-- title:
--   Cauchy: top sub le
-- statement:
--   The Cauchy construction uses the top sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyRegularityCauchyEstimate.lean#L104-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyRegularityCauchyEstimate.lean#L104-L123

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cauchy

theorem GlobalTheory.Mean4O.Cauchy.top_sub_le {e : ℕ} {M : Man e} (K : Calc M) (v : K.V) (g g' : M.Fun) (hg : M.Smooth g) (hg' : M.Smooth g')
    (S : ∀ σ, LocPot (M.X σ) → Prop) (h1 : ∀ σ, S σ (K.c1 (v + K.ar g) σ)) (h2 : ∀ σ, S σ (K.c1 (v + K.ar g') σ))
    (b : Fin (M.n + 1) → ℝ)
    (hb : ∀ σ (P : Fin e → LocPot (M.X σ)), (∀ i, S σ (P i)) → |mInt (M.A σ) P (g' σ - g σ)| ≤ b σ) :
    |K.top (v + K.ar g) - K.top (v + K.ar g')| ≤ (e + 1 : ℝ) * (M.κ * ∑ σ, b σ) := by sorry
