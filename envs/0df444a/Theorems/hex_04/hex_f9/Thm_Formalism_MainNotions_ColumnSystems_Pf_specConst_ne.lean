-- Prove2me | Theorems.hex_04.hex_f9.Thm_Formalism_MainNotions_ColumnSystems_Pf_specConst_ne
-- name    : Formalism.MainNotions.ColumnSystems.Pf.specConst_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:12:41.6521+00:00
-- url     : https://prove2.me/theorems/04f909b7-fdb1-5377-a123-b5a70b18b578
-- title:
--   Pf: spec Const ne
-- statement:
--   The Pf construction uses the spec Const ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MemIntPolOfCoeff.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MemIntPolOfCoeff.lean#L92-L98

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

theorem Formalism.MainNotions.ColumnSystems.Pf.specConst_ne (p : ℕ) {s r : ℕ} (S : SegData s) (b : SegBlock s r) : specConst p S b ≠ 0 := by sorry
