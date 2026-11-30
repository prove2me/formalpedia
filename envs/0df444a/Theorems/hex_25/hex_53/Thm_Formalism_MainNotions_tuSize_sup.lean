-- Prove2me | Theorems.hex_25.hex_53.Thm_Formalism_MainNotions_tuSize_sup
-- name    : Formalism.MainNotions.tuSize_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:04.702476+00:00
-- url     : https://prove2.me/theorems/25537860-e39a-5186-b12d-998c571f2bd9
-- title:
--   Main Notions: tu Size sup
-- statement:
--   The Main Notions construction uses the tu Size sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L182-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L182-L190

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

theorem Formalism.MainNotions.tuSize_sup (C3 : ℝ) (hC3 : 0 ≤ C3) (eps : ℝ) (h1 : 0 < eps) (h2 : eps < 1 / 52) :
    ∃ cT : ℝ → ℝ, ∀ Fm : FamP eps, cT Fm.CYL ≤ Fm.CTu → StandardLattice.FamilyMassVolumeBounds Fm → StandardLattice.FamilyTheoremThree Fm C3 → StandardLattice.FamilyPartFour Fm C3 →
      TuSize Fm := by sorry
