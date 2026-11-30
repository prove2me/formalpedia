-- Prove2me | Theorems.hex_14.hex_5e.Thm_Formalism_MainNotions_TestSideCounting_subst_Del
-- name    : Formalism.MainNotions.TestSideCounting.subst_Del
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:49:42.3135+00:00
-- url     : https://prove2.me/theorems/145ef54a-c533-5233-ac00-e017d2874af4
-- title:
--   Test Side Counting: subst Del
-- statement:
--   The Test Side Counting construction uses the subst Del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean#L62-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean#L62-L78

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  {r k : ℕ}

theorem Formalism.MainNotions.TestSideCounting.subst_Del (w : O) (F : Frames n' r) {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (hn : Even n') (hrk : r ≤ k)
    {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (j : ℤ) :
    subst p n' O w n' r g (Del p n' O F g j) = map (algebraMap O (KK O))
      (pmat O hrk (fun l => posOf n' (F.fr j l.val)) (fun l => p ^ (zF F j - F.fr j l.val).toNat)).det := by sorry
