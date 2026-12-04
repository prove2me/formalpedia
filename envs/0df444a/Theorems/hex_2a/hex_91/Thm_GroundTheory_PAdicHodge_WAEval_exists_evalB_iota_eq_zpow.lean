-- Prove2me | Theorems.hex_2a.hex_91.Thm_GroundTheory_PAdicHodge_WAEval_exists_evalB_iota_eq_zpow
-- name    : GroundTheory.PAdicHodge.WAEval.exists_evalB_iota_eq_zpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:08:47.604866+00:00
-- url     : https://prove2.me/theorems/2a91f466-a757-560b-9b21-30d897c45d2e
-- title:
--   WAEval: exists eval B iota eq zpow
-- statement:
--   The WAEval construction uses the exists eval B iota eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L753-L784
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L753-L784

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
set_option maxHeartbeats 2000000

theorem GroundTheory.PAdicHodge.WAEval.exists_evalB_iota_eq_zpow (hρ : (p : ℝ)⁻¹ < ρ) {w : (𝓣).RobbaExt ρ} {c : ℤ}
    (hw : (𝓣).extNorm ρ (inversePRadius p hρ) w ≤ (p : ℝ) ^ (-c)) (m : ℕ) :
    ∃ y : AInf ℂ_[p] p, evalB ℂ_[p] p (m + 1) (iota p hρ w) =
      Ideal.Quotient.mk _ (((pUnit p ^ (c - m) : 𝔸ˣ) : 𝔸) * algebraMap _ 𝔸 y) := by sorry
