-- Prove2me | Theorems.hex_02.hex_d0.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_derivation_monomial
-- name    : Formalism.MainNotions.G.GLWeightTheory.gl_derivation_monomial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:30:44.127056+00:00
-- url     : https://prove2.me/theorems/02d03560-6214-5cbd-96e1-2eaaaeb3ba9f
-- title:
--   GLWeight Theory: gl derivation monomial
-- statement:
--   The GLWeight Theory construction uses the gl derivation monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GlOperatorPreservesMultidegree.lean#L67-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GlOperatorPreservesMultidegree.lean#L67-L78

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
open Classical

theorem Formalism.MainNotions.G.GLWeightTheory.gl_derivation_monomial (LL : Letters ι) (S : Set ι) (a b : Fin n) (m : ι × Fin n →₀ ℕ) (c : K) :
    glDerivation K LL S a b (monomial m c) =
      ∑ l : ι, if l ∈ S then
        (if LL.vec l then monomial (m - Finsupp.single (l, b) 1 + Finsupp.single (l, a) 1) (c * (m (l, b) : K))
         else -monomial (m - Finsupp.single (l, a) 1 + Finsupp.single (l, b) 1) (c * (m (l, a) : K)))
      else 0 := by sorry
