-- Prove2me | Theorems.hex_0d.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_Nblk_ne
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Nblk_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:34.983031+00:00
-- url     : https://prove2.me/theorems/0d712705-a229-4627-a84c-163017366c29
-- title:
--   Pf: Nblk ne
-- statement:
--   The Pf construction uses the Nblk ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MemIntPolOfCoeff.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MemIntPolOfCoeff.lean#L167-L170

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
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

theorem Formalism.MainNotions.ColumnSystems.Pf.Nblk_ne (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m) :
    Nblk C0 CE1 CE2 X j b ≠ 0 := by sorry
