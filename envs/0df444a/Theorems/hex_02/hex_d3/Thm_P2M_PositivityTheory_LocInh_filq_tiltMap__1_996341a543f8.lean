-- Prove2me | Theorems.hex_02.hex_d3.Thm_P2M_PositivityTheory_LocInh_filq_tiltMap__1_996341a543f8
-- name    : P2M_PositivityTheory_LocInh_filq_tiltMap__1_996341a543f8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:45.347047+00:00
-- url     : https://prove2.me/theorems/02d3846b-7c46-5b30-acd7-a6d9c70f51c2
-- title:
--   P2 M Positivity Theory Loc Inh filq tilt Map  1 996341a543f8: P2 M Positivity Theory Loc Inh filq tilt Map  1 996341a543f8
-- statement:
--   The P2 M Positivity Theory Loc Inh filq tilt Map  1 996341a543f8 construction uses the P2 M Positivity Theory Loc Inh filq tilt Map  1 996341a543f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean#L33-L37

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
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
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}

theorem P2M_PositivityTheory_LocInh_filq_tiltMap__1_996341a543f8 (AI : LocAinf l P) : Per6.tiltMap l AI.ε1 =
    (frobeniusEquiv (PreTilt ↥(normInteger ℂ_[l]) l) l).symm (Per6.tiltMap l AI.ε) := by sorry

alias «PositivityTheory».«LocInh».«filq_tiltMap_ε1» := P2M_PositivityTheory_LocInh_filq_tiltMap__1_996341a543f8
