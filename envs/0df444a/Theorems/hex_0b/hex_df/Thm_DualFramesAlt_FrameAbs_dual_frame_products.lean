-- Prove2me | Theorems.hex_0b.hex_df.Thm_DualFramesAlt_FrameAbs_dual_frame_products
-- name    : DualFramesAlt.FrameAbs.dual_frame_products
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:16:07.045982+00:00
-- url     : https://prove2.me/theorems/0bdff109-d48f-5e78-afb0-4cadb07df90f
-- title:
--   Frame Abs: dual frame products
-- statement:
--   The Frame Abs construction uses the dual frame products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L294-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L294-L338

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

theorem DualFramesAlt.FrameAbs.dual_frame_products (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M) (c : A)
    (hcO : ∃ o : O, c = algebraMap O A o) (H F : Matrix (Fin d) (Fin d) A)
    (hH : IsFrame σ Γ π c M H) (hF : IsDualFrame σ Γ π c M F)
    (hc : ∀ a : A, c * a ∈ (Ideal.span {π ^ M} : Ideal A) → a ∈ (Ideal.span {π ^ M} : Ideal A)) :
    MatIn (Ideal.span {π ^ M}) (F * H - c ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) ∧
    MatIn (Ideal.span {π ^ M}) (H * F - c ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) := by sorry
