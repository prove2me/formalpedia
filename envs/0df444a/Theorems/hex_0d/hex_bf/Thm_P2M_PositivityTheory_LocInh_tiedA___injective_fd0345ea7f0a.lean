-- Prove2me | Theorems.hex_0d.hex_bf.Thm_P2M_PositivityTheory_LocInh_tiedA___injective_fd0345ea7f0a
-- name    : P2M_PositivityTheory_LocInh_tiedA___injective_fd0345ea7f0a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:27.148672+00:00
-- url     : https://prove2.me/theorems/0dbfb8cf-7143-5977-8fab-87e9a20e5791
-- title:
--   P2 M Positivity Theory Loc Inh tied A   injective fd0345ea7f0a: P2 M Positivity Theory Loc Inh tied A   injective fd0345ea7f0a
-- statement:
--   The P2 M Positivity Theory Loc Inh tied A   injective fd0345ea7f0a construction uses the P2 M Positivity Theory Loc Inh tied A   injective fd0345ea7f0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L44-L45

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}

theorem P2M_PositivityTheory_LocInh_tiedA___injective_fd0345ea7f0a (P : LocPrime l) : Function.Injective P.φB := by sorry

alias «PositivityTheory».«LocInh».«tiedA_φ_injective» := P2M_PositivityTheory_LocInh_tiedA___injective_fd0345ea7f0a
