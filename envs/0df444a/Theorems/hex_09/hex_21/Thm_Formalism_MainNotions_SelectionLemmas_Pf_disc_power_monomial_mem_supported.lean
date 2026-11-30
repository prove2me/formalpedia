-- Prove2me | Theorems.hex_09.hex_21.Thm_Formalism_MainNotions_SelectionLemmas_Pf_disc_power_monomial_mem_supported
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.disc_power_monomial_mem_supported
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:16:05.118804+00:00
-- url     : https://prove2.me/theorems/0921bb21-911b-5569-8290-6bd6e83cd18d
-- title:
--   Pf: disc power monomial mem supported
-- statement:
--   The Pf construction uses the disc power monomial mem supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L119-L125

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.disc_power_monomial_mem_supported (O : Type) [CommRing O] (j : ℤ) (b : ℤ → ℕ) (s : Set (ℤ × Fin r))
    (h : ∀ (a c : Fin r), (X.F.fr (j - 1) a.val, c) ∈ s) : X.discPowerTimesMonomial p K O j b ∈ supported O s := by sorry
