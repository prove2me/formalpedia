-- Prove2me | Theorems.hex_0e.hex_a7.Thm_GlobalTheory_AtTypeClosed_powChars_ok
-- name    : GlobalTheory.AtTypeClosed.powChars_ok
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:45.47365+00:00
-- url     : https://prove2.me/theorems/0ea778de-8866-517e-98e3-1d26d1f937dd
-- title:
--   At Type Closed: pow Chars ok
-- statement:
--   The At Type Closed construction uses the pow Chars ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L51-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean#L51-L80

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.AtTypeClosed.powChars_ok (hPr : Pr.Ok) {m₀ : ℕ} {Ch : Chars X Pr (m₀ + 1)} (hCh : Ch.Ok) {m : ℕ} (hm : ∀ i, 2 * m + 1 < Pr.g i) :
    (powChars Ch m).Ok := by sorry
