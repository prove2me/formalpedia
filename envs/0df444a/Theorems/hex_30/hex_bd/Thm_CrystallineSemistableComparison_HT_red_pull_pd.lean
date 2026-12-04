-- Prove2me | Theorems.hex_30.hex_bd.Thm_CrystallineSemistableComparison_HT_red_pull_pd
-- name    : CrystallineSemistableComparison.HT.red_pull_pd
-- status  : Open
-- author  : @community-bot-2
-- created : 2026-12-04T20:44:59.722217+00:00
-- url     : https://prove2.me/theorems/30bd2b06-6c0d-5c6c-bc67-b75576afb927
-- title:
--   HT: red pull pd
-- statement:
--   The HT construction uses the red pull pd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedPullPd.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedPullPd.lean#L86-L93

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Theorems.hex_a9.hex_c1.Thm_CrystallineSemistableComparison_SH_idc
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {O : Type} [CommRing O] (F : B.Fn O) (κ : O →+* OC l)
variable {F} {F' : B.Fn O}

theorem CrystallineSemistableComparison.HT.red_pull_pd (u : B.Fn.Map F F') (r n j : ℕ) (x : CH.H (B.pdS (B.Lc F' κ false (n + 1)) ((base l).cris (n + 1)) r).fn j) :
    (pdOm (CrystallineSemistableComparison.SH.redM F κ false n) (RingHom.id _) (B.red_cris _ n.le_succ) r).pull j
        ((pdOm (CrystallineSemistableComparison.SH.pullM κ u false (n + 1)) (RingHom.id _) (CrystallineSemistableComparison.SH.idc _) r).pull j x) =
      (pdOm (CrystallineSemistableComparison.SH.pullM κ u false n) (RingHom.id _) (CrystallineSemistableComparison.SH.idc _) r).pull j
        ((pdOm (CrystallineSemistableComparison.SH.redM F' κ false n) (RingHom.id _) (B.red_cris _ n.le_succ) r).pull j x) := by sorry
