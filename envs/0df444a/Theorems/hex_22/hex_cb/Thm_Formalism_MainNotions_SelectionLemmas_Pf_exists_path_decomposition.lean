-- Prove2me | Theorems.hex_22.hex_cb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_exists_path_decomposition
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.exists_path_decomposition
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:16:03.01106+00:00
-- url     : https://prove2.me/theorems/22cb1940-781a-54dd-ae1d-4605eae74ef2
-- title:
--   Pf: exists path decomposition
-- statement:
--   The Pf construction uses the exists path decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L52-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L52-L69

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.exists_path_decomposition (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) (hX : X.Hyp p K) (j : ℤ) (b : ℤ → ℕ)
    (q : X.Idx p K j (X.restr j b)) :
    ∃ (dd b' b'' : Fin (segN X.F j) → ℕ) (P : PPath (r + K) (segN X.F j) (segLL X.F j) dd)
      (P1 : PPath r (segN X.F j) (segLL X.F j) b') (P2 : PPath K (segN X.F j) (segLL X.F j) b''),
      P.mu = q.1.1 ∧ P1.mu = plPart q.1.1 ∧ P2.mu = tanPart q.1.1 ∧ (∀ i, b' i + b'' i = dd i) ∧
      (∀ i, Formalism.MainNotions.CovariantDegrees.CondC (segLL X.F j) (plPart q.1.1) (tanPart q.1.1) i) ∧
      X.IsPATH p K j (X.restr j b) q.1.1 dd ∧ X.IsGood p K j (X.restr j b) q.1.1 ∧
      IsSt (tanPart q.1.1) q.1.2.1 ∧
      (∀ v, q.1.2.2 v + 2 * X.beS p K j (X.restr j b) < X.Qc p K j) ∧
      ∀ (i : Fin (segN X.F j)) (i' : Fin r), segE X.F j i = X.F.fr j i'.val →
        dd i + ∑ c, q.1.2.2 (i', c) = X.restr j b (X.F.fr j i'.val) := by sorry
