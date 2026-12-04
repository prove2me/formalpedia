-- Prove2me | Theorems.hex_2c.hex_89.Thm_GroundTheory_PAdicHodge_WAEval_iterate_tildeFrobSymm_ofRad
-- name    : GroundTheory.PAdicHodge.WAEval.iterate_tildeFrobSymm_ofRad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:08:49.135675+00:00
-- url     : https://prove2.me/theorems/2c899cda-475b-597b-a654-1592158eebb3
-- title:
--   WAEval: iterate tilde Frob Symm of Rad
-- statement:
--   The WAEval construction uses the iterate tilde Frob Symm of Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L905-L916
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L905-L916

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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

theorem GroundTheory.PAdicHodge.WAEval.iterate_tildeFrobSymm_ofRad (N : ℕ) : ∀ (τ : Set.Ioo (0 : ℝ) 1) (y : (𝓣).RobbaExt τ),
    ∃ (τ' : Set.Ioo (0 : ℝ) 1) (y' : (𝓣).RobbaExt τ'),
      (frob ℂ_[p] p).tildeFrobSymm^[N] ((𝓣).ofRad τ y) = (𝓣).ofRad τ' y' ∧
        (τ' : ℝ) = (τ : ℝ) ^ ((p : ℝ)⁻¹ ^ N) := by sorry
