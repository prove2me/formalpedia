-- Prove2me | Theorems.hex_34.hex_ac.Thm_GroundTheory_PAdicHodge_WAFrac_galB_algebraMap_eq_of_smul_eq
-- name    : GroundTheory.PAdicHodge.WAFrac.galB_algebraMap_eq_of_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:08:59.253981+00:00
-- url     : https://prove2.me/theorems/34ac52a0-1e31-592d-8394-ae57f36ad17a
-- title:
--   WAFrac: gal B algebra Map eq of smul eq
-- statement:
--   The WAFrac construction uses the gal B algebra Map eq of smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracLemmaO.lean#L112-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracLemmaO.lean#L112-L118

import Mathlib
import Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WAFrac.galB_algebraMap_eq_of_smul_eq {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : Gal(PadicAlgCl p/K)) {b : BCrisPlus ℂ_[p] p}
    {q : ℚ_[p]} (h : σ • b = algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q * b) :
    galB hε σ (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) b) =
      algebraMap ℚ_[p] (BCris hε) q * algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) b := by sorry
