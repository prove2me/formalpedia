-- Prove2me | Theorems.hex_41.hex_f6.Thm_GroundTheory_PAdicHodge_WAFrac_exists_assoc_ptSeq
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_assoc_ptSeq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:04:01.902158+00:00
-- url     : https://prove2.me/theorems/41f6e2ba-590b-5a28-a944-033152175e19
-- title:
--   WAFrac: exists assoc pt Seq
-- statement:
--   The WAFrac construction uses the exists assoc pt Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L326-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L326-L346

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.WAFrac.exists_assoc_ptSeq (σ : Gal(PadicAlgCl p/K)) (P0 : (𝓣).Pt)
    (h : ∃ u : (𝓣).int, IsUnit u ∧ ((galIso σ).ψ P0.1 : WC p) = u * P0.1) (n : ℕ) :
    ∃ u : (𝓣).int, IsUnit u ∧ ((galPt σ (ptSeq P0 n)).1 : WC p) = u * (ptSeq P0 n).1 := by sorry
