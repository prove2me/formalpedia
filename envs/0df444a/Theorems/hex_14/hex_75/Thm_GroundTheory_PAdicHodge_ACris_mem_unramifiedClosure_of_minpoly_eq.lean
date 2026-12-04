-- Prove2me | Theorems.hex_14.hex_75.Thm_GroundTheory_PAdicHodge_ACris_mem_unramifiedClosure_of_minpoly_eq
-- name    : GroundTheory.PAdicHodge.ACris.mem_unramifiedClosure_of_minpoly_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:31:52.717766+00:00
-- url     : https://prove2.me/theorems/1475b83e-0350-5899-8514-f9daf2d3a031
-- title:
--   ACris: mem unramified Closure of minpoly eq
-- statement:
--   The ACris construction uses the mem unramified Closure of minpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L197-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L197-L203

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)

theorem GroundTheory.PAdicHodge.ACris.mem_unramifiedClosure_of_minpoly_eq {β β₁ : PadicAlgCl p}
    (h : minpoly ℚ_[p] β = minpoly ℚ_[p] β₁) (h₁ : β₁ ∈ unramifiedClosure p) :
    β ∈ unramifiedClosure p := by sorry
