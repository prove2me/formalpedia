-- Prove2me | Theorems.hex_07.hex_7e.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7
-- name    : P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:10:11.679481+00:00
-- url     : https://prove2.me/theorems/077eed72-98cb-53a8-b0e8-77a7668fc154
-- title:
--   P2 M Formalism Basic Notions Cmp Tie Compat  D 7a1f5880eda7: P2 M Formalism Basic Notions Cmp Tie Compat  D 7a1f5880eda7
-- statement:
--   The P2 M Formalism Basic Notions Cmp Tie Compat  D 7a1f5880eda7 construction uses the P2 M Formalism Basic Notions Cmp Tie Compat  D 7a1f5880eda7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L53-L55

import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_81.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
variable {l} {eB : Per.Bcris l ≃+* Per6.Bcris l} {eD : Per.BdR l ≃+* Per6.BdR l} {eP : Per.BdRp l ≃+* Per6.BdRp l}

theorem P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7 (h : Compat l eB eD eP) :
    ∀ (g : GQ l) (x : Per.BdR l), eD (Per.σD g x) = Per6.σD g (eD x) := by sorry

alias «Formalism».«BasicNotions».«CmpTie».«Compat».«σD» := P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7
