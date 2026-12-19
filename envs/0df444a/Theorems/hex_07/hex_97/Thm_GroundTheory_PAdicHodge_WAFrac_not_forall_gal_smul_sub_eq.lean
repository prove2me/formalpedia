-- Prove2me | Theorems.hex_07.hex_97.Thm_GroundTheory_PAdicHodge_WAFrac_not_forall_gal_smul_sub_eq
-- name    : GroundTheory.PAdicHodge.WAFrac.not_forall_gal_smul_sub_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:18:28.77776+00:00
-- url     : https://prove2.me/theorems/0797c92f-0bfe-5e6a-94e5-0a38e589ae11
-- title:
--   WAFrac: not forall gal smul sub eq
-- statement:
--   The WAFrac construction uses the not forall gal smul sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L128-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L128-L144

import Mathlib
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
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
open GroundTheory.PAdicHodge.WAFrac
open ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000

theorem GroundTheory.PAdicHodge.WAFrac.not_forall_gal_smul_sub_eq [FiniteDimensional ℚ_[p] K] {y : 𝔹dR} (hy : y ∈ fracBCris hε hζ) :
    ¬ ∀ σ : Gal(PadicAlgCl p/K), σ • y - y =
      iotaB hε hζ (algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε) := by sorry
