-- Prove2me | Theorems.hex_15.hex_96.Thm_GroundTheory_PAdicHodge_WAFrac_isUnit_of_eq_mul_of_ptRad_eq
-- name    : GroundTheory.PAdicHodge.WAFrac.isUnit_of_eq_mul_of_ptRad_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:09:25.151355+00:00
-- url     : https://prove2.me/theorems/1596e936-9b16-5c8d-b096-8d74fee91ad4
-- title:
--   WAFrac: is Unit of eq mul of pt Rad eq
-- statement:
--   The WAFrac construction uses the is Unit of eq mul of pt Rad eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean#L59-L70

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem GroundTheory.PAdicHodge.WAFrac.isUnit_of_eq_mul_of_ptRad_eq {P Q : (𝓣).Pt} {B : (𝓣).int} (h : P.1 = Q.1 * B)
    (hr : (𝓣).ptRad P.1 = (𝓣).ptRad Q.1) : IsUnit B := by sorry
