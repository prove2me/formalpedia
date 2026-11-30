-- Prove2me | Theorems.hex_37.hex_76.Thm_Formalism_MainNotions_tuSize_thr
-- name    : Formalism.MainNotions.tuSize_thr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:14:41.105102+00:00
-- url     : https://prove2.me/theorems/3776da44-12ca-5cd8-bd42-94f3fc9ae7ad
-- title:
--   Main Notions: tu Size thr
-- statement:
--   The Main Notions construction uses the tu Size thr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L294-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L294-L305

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions

theorem Formalism.MainNotions.tuSize_thr (C3 : ℝ) (hC3 : 0 ≤ C3) (eps : ℝ) (h1 : 0 < eps) (h2 : eps < 1 / 52) :
    ∃ cT : ℝ → ℝ, ∀ K : TransportedAlt, (∀ l, cT (l.getD 6 0) ≤ K.mid l) → ∀ Fm : FamP eps, K.mid Fm.cOut ≤ Fm.CTu →
      StandardLattice.FamilyMassVolumeBounds Fm → StandardLattice.FamilyTheoremThree Fm C3 → StandardLattice.FamilyPartFour Fm C3 → TuSize Fm := by sorry
