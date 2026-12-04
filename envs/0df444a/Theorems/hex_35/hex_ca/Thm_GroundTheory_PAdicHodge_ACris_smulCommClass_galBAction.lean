-- Prove2me | Theorems.hex_35.hex_ca.Thm_GroundTheory_PAdicHodge_ACris_smulCommClass_galBAction
-- name    : GroundTheory.PAdicHodge.ACris.smulCommClass_galBAction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:47:37.143395+00:00
-- url     : https://prove2.me/theorems/35cac365-6d2f-5a25-9c03-c2d65de23466
-- title:
--   ACris: smul Comm Class gal BAction
-- statement:
--   The ACris construction uses the smul Comm Class gal BAction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/GalSmulAlgebraMapPadicPlus.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/GalSmulAlgebraMapPadicPlus.lean#L42-L48

import Mathlib
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.smulCommClass_galBAction :
    letI := galBAction (K := K) hε
    SMulCommClass Gal(PadicAlgCl p/K) ℚ_[p] (BCris hε) := by sorry
