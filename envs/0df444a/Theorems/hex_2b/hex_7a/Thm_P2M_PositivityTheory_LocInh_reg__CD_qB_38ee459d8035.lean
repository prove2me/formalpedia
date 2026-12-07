-- Prove2me | Theorems.hex_2b.hex_7a.Thm_P2M_PositivityTheory_LocInh_reg__CD_qB_38ee459d8035
-- name    : P2M_PositivityTheory_LocInh_reg__CD_qB_38ee459d8035
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:29:02.231815+00:00
-- url     : https://prove2.me/theorems/2b7a6fb2-f2ab-5ce2-aad5-8d61e78f051d
-- title:
--   P2 M Positivity Theory Loc Inh reg  CD q B 38ee459d8035: P2 M Positivity Theory Loc Inh reg  CD q B 38ee459d8035
-- statement:
--   The P2 M Positivity Theory Loc Inh reg  CD q B 38ee459d8035 construction uses the P2 M Positivity Theory Loc Inh reg  CD q B 38ee459d8035 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AwayExistsSelf.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AwayExistsSelf.lean#L129-L131

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {ε : PreTilt (normInteger ℂ_[l]) l} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l).symm ε) ≠ 1)

theorem P2M_PositivityTheory_LocInh_reg__CD_qB_38ee459d8035 (q : ℚ_[l]) : ιCD l (qB l q) = algebraMap ℚ_[l] (Per6.BdR l) q := by sorry

alias «PositivityTheory».«LocInh».«reg_ιCD_qB» := P2M_PositivityTheory_LocInh_reg__CD_qB_38ee459d8035
