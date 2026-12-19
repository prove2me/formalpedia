-- Prove2me | Theorems.hex_22.hex_ff.Thm_GroundTheory_PAdicHodge_WAFrac_exists_eigen_vanishing
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_eigen_vanishing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:04:20.876906+00:00
-- url     : https://prove2.me/theorems/22ff9580-add3-513f-bb74-f4aa1d2b44f0
-- title:
--   WAFrac: exists eigen vanishing
-- statement:
--   The WAFrac construction uses the exists eigen vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L435-L591
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L435-L591

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 4000000
include hε hζ

theorem GroundTheory.PAdicHodge.WAFrac.exists_eigen_vanishing {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (H : Subgroup Gal(PadicAlgCl p/K)) {ξ' : (𝓣).int} (hξ' : (𝓣).IsPrimOne ξ')
    (hfix : ∀ σ ∈ H, ∃ u : (𝓣).int, IsUnit u ∧ ((galIso σ).ψ ξ' : WC p) = u * ξ') :
    ∃ (k : ℕ) (z : (𝓣).RobbaTilde), z ≠ 0 ∧
      (frob ℂ_[p] p).tildeFrob z = (p : (𝓣).RobbaTilde) ^ (k + 1) * z ∧
      (∀ σ ∈ H, ∃ q : ℚ_[p], q ≠ 0 ∧ (galIso σ).tildeMap z = padicToTilde p q * z) ∧
      (∀ ρ : Set.Ioo (0 : ℝ) 1, ∃ w : (𝓣).RobbaExt ρ, (𝓣).ofRad ρ w = z) ∧
      ∀ (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (𝓣).ptRad ξ' < ρ) (w : (𝓣).RobbaExt ρ), (𝓣).ofRad ρ w = z →
        (𝓣).ptEval hξ' hρ.le w = 0 := by sorry
