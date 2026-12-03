-- Prove2me | Theorems.hex_22.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_integral_monoInner_ex_a718f295fea3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_integral_monoInner_ex_a718f295fea3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T02:35:00.606886+00:00
-- url     : https://prove2.me/theorems/229eeaeb-8760-5e98-847e-da5b229edadf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono integral mono Inner ex a718f295fea3: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono integral mono Inner ex
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono integral mono Inner ex a718f295fea3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono integral mono Inner ex a718f295fea3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L181-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L181-L194

import Mathlib
import Definitions.hex_9b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseChiParts
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Definitions.hex_a6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStD
import Definitions.hex_e8.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGramMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGramMono
variable {D : ℕ}
variable {n r : ℕ} (b : Fin r → MvPolynomial (Ix (Veronese.Idx D)) ℚ)
  (A : Matrix (Fin r) (Fin (Finset.Nat.antidiagonalTuple (D + 1) (2 * n)).card) ℤ)
  (hA : ∀ k, aeval (Veronese.x D) (b k) =
    ∑ l, (A k l : Veronese.Fld D) * ∏ i, Veronese.t D i ^ adtEnum D (2 * n) l i)
include hA
omit hA

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_integral_monoInner_ex_a718f295fea3 (i j : Fin (Finset.Nat.antidiagonalTuple (D + 1) (2 * n)).card) :
    ∫ p : CP D, monoInner (2 * n) (ex D (2 * n) i) (ex D (2 * n) j) p.rep ∂CP.fsMeasure D =
      if i = j then ((monoNormSq (adtEnum D (2 * n) i) : ℝ) : ℂ) else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«integral_monoInner_ex» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_integral_monoInner_ex_a718f295fea3
