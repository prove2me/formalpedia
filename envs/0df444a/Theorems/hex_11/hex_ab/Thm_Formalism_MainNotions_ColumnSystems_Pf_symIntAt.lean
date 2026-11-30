-- Prove2me | Theorems.hex_11.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_symIntAt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.symIntAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:58:45.078332+00:00
-- url     : https://prove2.me/theorems/11ab6642-81ce-510d-a705-9f5f933e86f8
-- title:
--   Pf: sym Int At
-- statement:
--   The Pf construction uses the sym Int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean#L69-L88

import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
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

theorem Formalism.MainNotions.ColumnSystems.Pf.symIntAt (C0 CE1 CE2 : ℝ) : SymIntAt C0 CE1 CE2 := by sorry
