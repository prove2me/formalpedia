-- Prove2me | Theorems.hex_00.hex_03.Thm_Formalism_BasicNotions_CmpTie_Compat_fil
-- name    : Formalism.BasicNotions.CmpTie.Compat.fil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:09:49.300492+00:00
-- url     : https://prove2.me/theorems/0003ba87-8bcb-5977-aa15-185e7444e8d8
-- title:
--   Compat: fil
-- statement:
--   The Compat construction uses the fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L65-L67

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

theorem Formalism.BasicNotions.CmpTie.Compat.fil (h : Compat l eB eD eP) :
    ∀ (a : ℤ) (x : Per.BdR l), x ∈ Per.FilD l a ↔ eD x ∈ Per6.FilD l a := by sorry
