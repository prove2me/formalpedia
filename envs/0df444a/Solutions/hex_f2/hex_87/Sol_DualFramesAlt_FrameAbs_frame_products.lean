-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.frame_products
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:02.811491+00:00
-- url     : https://prove2.me/submissions/a898ab75-4362-4e5f-92cb-e4780b2494f7

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_b2.hex_ab.Thm_DualFramesAlt_FrameAbs_prod_ev_mem
import Theorems.hex_0b.hex_df.Thm_DualFramesAlt_FrameAbs_dual_frame_products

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
namespace DualFramesAlt.FrameAbs
theorem _root_.solution {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A}
    {Γ : Matrix (Fin d) (Fin d) A} {π : A} {ev : ℕ → A} (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M)
    (H F : Matrix (Fin d) (Fin d) A)
    (hH : IsFrame σ Γ π (∏ y ∈ Finset.Ico 1 M, ev y) M H)
    (hF : IsDualFrame σ Γ π (∏ y ∈ Finset.Ico 1 M, ev y) M F)
    (hc : ∀ a : A, (∏ y ∈ Finset.Ico 1 M, ev y) * a ∈ (Ideal.span {π ^ M} : Ideal A) →
      a ∈ (Ideal.span {π ^ M} : Ideal A)) :
    MatIn (Ideal.span {π ^ M}) (F * H - (∏ y ∈ Finset.Ico 1 M, ev y) ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) ∧
    MatIn (Ideal.span {π ^ M}) (H * F - (∏ y ∈ Finset.Ico 1 M, ev y) ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) :=
  dual_frame_products h M hM _ (prod_ev_mem h M) H F hH hF hc
end DualFramesAlt.FrameAbs
