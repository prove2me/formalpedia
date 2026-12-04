-- Prove2me | Theorems.hex_00.hex_d7.Thm_GlobalTheory_AtTypeClosed_powChars_ne_one
-- name    : GlobalTheory.AtTypeClosed.powChars_ne_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:43.360114+00:00
-- url     : https://prove2.me/theorems/00d73df8-f79c-5b02-b3a0-814f7da4a876
-- title:
--   At Type Closed: pow Chars ne one
-- statement:
--   The At Type Closed construction uses the pow Chars ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L82-L87

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AtTypeClosed
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
variable {X : Fields} {Pr : Primes X}

theorem GlobalTheory.AtTypeClosed.powChars_ne_one {m₀ m : ℕ} {Ch : Chars X Pr (m₀ + 1)} (h : (powChars Ch (m + 2)).Ok) (w : {w // w ∈ Pr.vGs}) :
    (powChars Ch (m + 2)).chi 0 w ≠ 1 := by sorry
