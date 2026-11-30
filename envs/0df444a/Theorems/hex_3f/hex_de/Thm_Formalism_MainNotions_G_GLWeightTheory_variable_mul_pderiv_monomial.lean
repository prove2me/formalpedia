-- Prove2me | Theorems.hex_3f.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_variable_mul_pderiv_monomial
-- name    : Formalism.MainNotions.G.GLWeightTheory.variable_mul_pderiv_monomial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:43:46.92676+00:00
-- url     : https://prove2.me/theorems/3fdec07c-cb00-561c-b196-4575a4ab3a46
-- title:
--   GLWeight Theory: variable mul pderiv monomial
-- statement:
--   The GLWeight Theory construction uses the variable mul pderiv monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GlOperatorPreservesMultidegree.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GlOperatorPreservesMultidegree.lean#L60-L64

import Definitions.hex_7e.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivationFinsetSumApply
import Definitions.hex_2d.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GlOperatorPreservesMultidegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.variable_mul_pderiv_monomial {σ : Type} (v w : σ) (m : σ →₀ ℕ) (c : K) :
    (X v : MvPolynomial σ K) * pderiv w (monomial m c) =
      monomial (m - Finsupp.single w 1 + Finsupp.single v 1) (c * (m w : K)) := by sorry
