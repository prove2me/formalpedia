-- Prove2me | Theorems.hex_2d.hex_a7.Thm_PositivityTheory_LocInh_reg_galB_eigen
-- name    : PositivityTheory.LocInh.reg_galB_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:29:22.659773+00:00
-- url     : https://prove2.me/theorems/2da74b25-8712-585a-ad2e-60d9ec1f8670
-- title:
--   Loc Inh: reg gal B eigen
-- statement:
--   The Loc Inh construction uses the reg gal B eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AwayExistsSelf.lean#L134-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AwayExistsSelf.lean#L134-L142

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
set_option maxHeartbeats 1600000

theorem PositivityTheory.LocInh.reg_galB_eigen {K : IntermediateField ℚ_[l] (Om l)} (σ : Gal(PadicAlgCl l/K))
    {b : Per6.Bcris l} {c : ACris.BCris hε} (e : ACris.iotaB hε hζ c = ιCD l b) {q : ℚ_[l]}
    (hq : Per6.σB (σ.restrictScalars ℚ_[l]) b = qB l q * b) :
    ACris.galB hε σ c = algebraMap ℚ_[l] (ACris.BCris hε) q * c := by sorry
