-- Prove2me | Theorems.hex_36.hex_35.Thm_GroundTheory_PAdicHodge_ACris_bCris_isRegular
-- name    : GroundTheory.PAdicHodge.ACris.bCris_isRegular
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:29:35.320688+00:00
-- url     : https://prove2.me/theorems/3635ee3d-5d89-59e1-8673-01b0c576d67e
-- title:
--   ACris: b Cris is Regular
-- statement:
--   The ACris construction uses the b Cris is Regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegularFinal.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegularFinal.lean#L32-L37

import Mathlib
import Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Theorems.hex_35.hex_ca.Thm_GroundTheory_PAdicHodge_ACris_smulCommClass_galBAction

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
open Module
variable {p : ℕ} [hp : Fact p.Prime]
open GroundTheory.PAdicHodge.ACris
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hζ
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

theorem GroundTheory.PAdicHodge.ACris.bCris_isRegular {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] :
    letI := isDomain_bCris hε hζ
    letI := galBAction (K := K) hε
    haveI := smulCommClass_galBAction (K := K) hε
    IsRegular Gal(PadicAlgCl p/K) ℚ_[p] (BCris hε) := by sorry
