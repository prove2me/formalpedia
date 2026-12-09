-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.memAt_of_wordConditionAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:13.058483+00:00
-- url     : https://prove2.me/submissions/c6481e5e-c140-464f-90d5-e11a8d8d0939

import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ca.hex_d4.Thm_Formalism_MainNotions_TestSideWords_memAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (C CLa : ℝ) (h5 : Lemma5aAt C CLa) (hW : WordConditionAt C CLa) : MemStep C CLa := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K _ _ hk hrk
    F nb B hD G hG
  rw [memAt_iff]
  have hM : ∀ f ∈ Submodule.span (KK O) (Set.range fun b =>
      symP p O hk hrk F (cPrime n' r TT.card c0 cpp cStar) (p ^ goodG' r de h x) (B b)),
      MemAtG 0 (1 / 8) p O hk F (flatDeg lam0) Y (orbitWindowCount r de h x) (goodG' r de h x)
        (cPrime n' r TT.card c0 cpp cStar) f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      exact h5 p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K hk hrk F nb B hD b
    | zero => exact memAtG_zero _ _ _ _ _ _ _ _ _ _ _
    | add y z _ _ hy hz => exact memAtG_add _ _ _ _ _ _ _ _ _ _ _ hy hz
    | smul c y _ hy => exact memAtG_smul _ _ _ _ _ _ _ _ _ _ _ c hy
  unfold OpCl at hG
  induction hG using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, l, h1, h2, rfl⟩ := hy
    exact hW p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K hk hrk F nb B hD f (hM f hf)
      l h1 h2
  | zero => exact memAtG_zero _ _ _ _ _ _ _ _ _ _ _
  | add y z _ _ hy hz => exact memAtG_add _ _ _ _ _ _ _ _ _ _ _ hy hz
  | smul c y _ hy => exact memAtG_smul _ _ _ _ _ _ _ _ _ _ _ c hy
end Formalism.MainNotions.TestSideWords
