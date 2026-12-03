-- Prove2me | Theorems.hex_26.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_pairVal_conj_map_2f54385f3cee
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_pairVal_conj_map_2f54385f3cee
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:57.227154+00:00
-- url     : https://prove2.me/theorems/26b3bbeb-8b49-5115-9e88-477c1c5c4eba
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono pair Val conj map 2f54385f3cee: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono pair Val conj map 2f54385f3c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono pair Val conj map 2f54385f3cee construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gram Mono pair Val conj map 2f54385f3cee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L160-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGramMono.lean#L160-L171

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_pairVal_conj_map_2f54385f3cee (k l : Fin r) (w : Fin (D + 1) → ℂ) :
    pairVal (Veronese.metric D) n (b k) (b l) (conjPt (Veronese.map D w)) =
      ∑ i, ∑ j, ((A k i : ℂ) * (A l j : ℂ)) * monoInner (2 * n) (ex D (2 * n) i) (ex D (2 * n) j) w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGramMono».«pairVal_conj_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGramMono_pairVal_conj_map_2f54385f3cee
