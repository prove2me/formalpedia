-- Prove2me | Theorems.hex_30.hex_a3.Thm_GroundTheory_PAdicHodge_WAFrac_eq_acrisToAnn
-- name    : GroundTheory.PAdicHodge.WAFrac.eq_acrisToAnn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:06:31.39376+00:00
-- url     : https://prove2.me/theorems/30a3633d-869b-5a09-b00b-5d76afcc4437
-- title:
--   WAFrac: eq acris To Ann
-- statement:
--   The WAFrac construction uses the eq acris To Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnCris.lean#L319-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnCris.lean#L319-L324

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
variable (hσ : (p : ℝ)⁻¹ ≤ σ0)
include hσ

theorem GroundTheory.PAdicHodge.WAFrac.eq_acrisToAnn {a : ACris ℂ_[p] p} {x : (𝓣).Ann ρ0 σ0}
    (h : ∀ N : ℕ, ∃ c : ACrisZero ℂ_[p] p,
      a - algebraMap _ (ACris ℂ_[p] p) c ∈ Ideal.span {(p : ACris ℂ_[p] p) ^ N} ∧
      ∀ r : AnnRad ρ0 σ0, (𝓣).annNorm ρ0 σ0 r (x - awayToAnn ρ0 σ0 (c : 𝔸)) ≤ (ρ0 : ℝ) ^ N) :
    x = acrisToAnn hσ a := by sorry
