-- Prove2me | Theorems.hex_12.hex_f1.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_tildeMap_mul
-- name    : GroundTheory.PAdicHodge.WittTilt.galIso_tildeMap_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:03:46.599152+00:00
-- url     : https://prove2.me/theorems/12f1cd0b-1694-558d-b009-8bd734472a4b
-- title:
--   Witt Tilt: gal Iso tilde Map mul
-- statement:
--   The Witt Tilt construction uses the gal Iso tilde Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L176-L178

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
open PhiGamma
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.WittTilt.galIso_tildeMap_mul (σ τ : Gal(PadicAlgCl p/K)) (x : (teichLift ℂ_[p] p).RobbaTilde) :
    (galIso (σ * τ)).tildeMap x = (galIso σ).tildeMap ((galIso τ).tildeMap x) := by sorry
