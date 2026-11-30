-- Prove2me | Theorems.hex_07.hex_c5.Thm_Formalism_MainNotions_G_ExtremalProjector_lemA
-- name    : Formalism.MainNotions.G.ExtremalProjector.lemA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:02.378129+00:00
-- url     : https://prove2.me/theorems/07c59d40-1dec-5329-b658-188f86f8b4b1
-- title:
--   Extremal Projector: lem A
-- statement:
--   The Extremal Projector construction uses the lem A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L157-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L157-L173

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

theorem Formalism.MainNotions.G.ExtremalProjector.lemA (hef : e * f = f * e + h) (hhf : h * f = f * h - (2 : K) • f) {v : V} {c : K} (hv : h v = c • v)
    (k : ℕ) : e ((f ^ (k + 1)) v) = (f ^ (k + 1)) (e v) + (((k : K) + 1) * (c - k)) • (f ^ k) v := by sorry
