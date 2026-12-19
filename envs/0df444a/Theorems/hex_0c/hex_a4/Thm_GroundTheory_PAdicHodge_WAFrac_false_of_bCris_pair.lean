-- Prove2me | Theorems.hex_0c.hex_a4.Thm_GroundTheory_PAdicHodge_WAFrac_false_of_bCris_pair
-- name    : GroundTheory.PAdicHodge.WAFrac.false_of_bCris_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:40.973789+00:00
-- url     : https://prove2.me/theorems/0ca4e043-7f4b-5164-8726-c85fac7630ac
-- title:
--   WAFrac: false of b Cris pair
-- statement:
--   The WAFrac construction uses the false of b Cris pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L108-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracB.lean#L108-L124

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

theorem GroundTheory.PAdicHodge.WAFrac.false_of_bCris_pair [FiniteDimensional ℚ_[p] K] {a b : BCris hε} (hb : b ≠ 0)
    (hrel : ∀ σ : Gal(PadicAlgCl p/K), galB hε σ a * b - a * galB hε σ b =
      algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε * galB hε σ b * b) :
    False := by sorry
