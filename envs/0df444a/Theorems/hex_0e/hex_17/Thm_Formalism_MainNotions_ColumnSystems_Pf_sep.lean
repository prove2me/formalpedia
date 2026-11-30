-- Prove2me | Theorems.hex_0e.hex_17.Thm_Formalism_MainNotions_ColumnSystems_Pf_sep
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:03.781128+00:00
-- url     : https://prove2.me/theorems/0e17db16-81b3-5c9b-9654-91080213f086
-- title:
--   Pf: sep
-- statement:
--   The Pf construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockEqSum.lean#L23-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockEqSum.lean#L23-L114

import Definitions.hex_8d.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Imports
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
import Definitions.hex_25.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockEqSum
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
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.sep (hp : 0 < X.p) (b b' : SegBlock (segS X.TT j) X.m)
    (hb : Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b)
    (hb' : Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b') (μ μ' : BV C0 CE1 CE2 X j →₀ ℕ)
    (hμ : HomExp C0 CE1 CE2 X j b μ) (hμ' : HomExp C0 CE1 CE2 X j b' μ')
    (he : ioExp C0 CE1 CE2 X j b μ = ioExp C0 CE1 CE2 X j b' μ') : b = b' := by sorry
