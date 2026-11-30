-- Prove2me | Theorems.hex_13.hex_06.Thm_P2M_Formalism_MainNotions_TestSideCounting_subst_Dtop__aff160c291ff
-- name    : P2M_Formalism_MainNotions_TestSideCounting_subst_Dtop__aff160c291ff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:45.72113+00:00
-- url     : https://prove2.me/theorems/130641af-a94d-5501-9fa0-a7e2ebeeeea2
-- title:
--   P2 M Formalism Main Notions Test Side Counting subst Dtop  aff160c291ff: P2 M Formalism Main Notions Test Side Counting subst Dtop  aff160c291ff
-- statement:
--   The P2 M Formalism Main Notions Test Side Counting subst Dtop  aff160c291ff construction uses the P2 M Formalism Main Notions Test Side Counting subst Dtop  aff160c291ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean#L80-L92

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

theorem P2M_Formalism_MainNotions_TestSideCounting_subst_Dtop__aff160c291ff (w : O) (F : Frames n' r) {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r)
    (hrk : r ≤ k) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (s : ℤ) :
    subst p n' O w n' r g (Dtop p n' O F hrk g s) = map (algebraMap O (KK O))
      (pmat O hrk (fun l => posOf n' (Arow F s l.val)) (fun l => p ^ (s - Arow F s l.val).toNat)).det := by sorry

alias «Formalism».«MainNotions».«TestSideCounting».«subst_Dtop'» := P2M_Formalism_MainNotions_TestSideCounting_subst_Dtop__aff160c291ff
