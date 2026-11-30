-- Prove2me | Theorems.hex_0d.hex_24.Thm_Formalism_MainNotions_G_ExtremalProjector_hF_pow
-- name    : Formalism.MainNotions.G.ExtremalProjector.hF_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:01.058312+00:00
-- url     : https://prove2.me/theorems/0d249bbf-5519-59ea-a073-3f96c22527ca
-- title:
--   Extremal Projector: h F pow
-- statement:
--   The Extremal Projector construction uses the h F pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L143-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L143-L155

import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Nat
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {e f h : Module.End K V}

theorem Formalism.MainNotions.G.ExtremalProjector.hF_pow (hhf : h * f = f * h - (2 : K) • f) {x : V} {c : K} (hx : h x = c • x) (k : ℕ) :
    h ((f ^ k) x) = (c - 2 * k) • (f ^ k) x := by sorry
