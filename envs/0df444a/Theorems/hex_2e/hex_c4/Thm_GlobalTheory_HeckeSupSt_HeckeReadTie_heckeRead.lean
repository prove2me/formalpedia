-- Prove2me | Theorems.hex_2e.hex_c4.Thm_GlobalTheory_HeckeSupSt_HeckeReadTie_heckeRead
-- name    : GlobalTheory.HeckeSupSt.HeckeReadTie.heckeRead
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:04.197295+00:00
-- url     : https://prove2.me/theorems/2ec47703-972c-5c22-bcc4-fa63f577385a
-- title:
--   Hecke Read Tie: hecke Read
-- statement:
--   The Hecke Read Tie construction uses the hecke Read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/HkSupSizedOfHkSup.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/HkSupSizedOfHkSup.lean#L30-L32

import Mathlib
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeSupportLattices
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeSupSt
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HeckeSupSt.HeckeReadTie.heckeRead (h : HeckeReadTie) : GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.HeckeRead := by sorry
