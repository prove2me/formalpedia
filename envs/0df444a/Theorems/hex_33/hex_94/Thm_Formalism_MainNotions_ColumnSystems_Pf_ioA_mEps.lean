-- Prove2me | Theorems.hex_33.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioA_mEps
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ioA_mEps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:26:08.667497+00:00
-- url     : https://prove2.me/theorems/3394af33-2085-554c-a98e-5d914ebe6b41
-- title:
--   Pf: io A m Eps
-- statement:
--   The Pf construction uses the io A m Eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SegmentBlockOfMonomial.lean#L64-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SegmentBlockOfMonomial.lean#L64-L83

import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (O : Type) [CommRing O] [IsDomain O] (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.ioA_mEps (ez ey : Fin (segS X.TT j) → Fin X.m → ℕ) (ax : Fin X.m → ℕ) :
    ioA (KK O) X.p C0 CE1 CE2 X j (rename (chainEmb (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t) (mEps (KK O) ez ey ax)) =
      (∏ i, ∏ c : Fin X.m, ((MvPolynomial.X ((topOdd X j i, true), c.succ) ^ (X.seg C0 CE1 CE2 j).P X.p i) ^ ez i c *
        (MvPolynomial.X ((topOdd X j i, false), c.succ) ^ (X.seg C0 CE1 CE2 j).P X.p i) ^ ey i c)) *
      ∏ c : Fin X.m, MvPolynomial.X ((topEnd X j, true), c.succ) ^ ax c := by sorry
