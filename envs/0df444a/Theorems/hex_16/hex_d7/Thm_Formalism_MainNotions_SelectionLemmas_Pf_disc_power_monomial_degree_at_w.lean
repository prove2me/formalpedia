-- Prove2me | Theorems.hex_16.hex_d7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_disc_power_monomial_degree_at_w
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.disc_power_monomial_degree_at_w
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:44:01.204969+00:00
-- url     : https://prove2.me/theorems/16d7e48f-003a-5718-b7c0-00b0d236fa60
-- title:
--   Pf: disc power monomial degree at w
-- statement:
--   The Pf construction uses the disc power monomial degree at w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialDegreeAtW.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialDegreeAtW.lean#L71-L80

import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.disc_power_monomial_degree_at_w (hX : X.Hyp p K) (j : ℤ) (b : ℤ → ℕ) (a0 : Fin r) :
    X.discPowerMonomialDegree p K j b (X.F.fr (j - 1) a0.val) =
      X.m0 K + ((b (X.F.fr (j - 1) a0.val) : ℤ) - X.Bw p K j (X.F.fr (j - 1) a0.val)).toNat := by sorry
