-- Prove2me | Theorems.hex_2c.hex_12.Thm_DualFramesAlt_FrameAbs_invariants_const
-- name    : DualFramesAlt.FrameAbs.invariants_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:16:12.100756+00:00
-- url     : https://prove2.me/theorems/2c12d692-d658-5593-9be2-b1e3ef8a8a20
-- title:
--   Frame Abs: invariants const
-- statement:
--   The Frame Abs construction uses the invariants const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L227-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L227-L251

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}

theorem DualFramesAlt.FrameAbs.invariants_const (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M) (a : A)
    (ha : σ a - a ∈ (Ideal.span {π ^ M} : Ideal A)) :
    ∃ o : O, a - algebraMap O A o ∈ (Ideal.span {π ^ M} : Ideal A) := by sorry
