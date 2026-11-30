-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiGamma.toWC_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:21.333936+00:00
-- url     : https://prove2.me/submissions/1b4a0531-ea9b-4784-a75a-dd75b05f4ad4

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase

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
open WittVector
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiGamma
variable (p : ℕ) [hp : Fact p.Prime]
namespace GroundTheory.PAdicHodge.PhiGamma
theorem _root_.solution (x : AInf ℂ_[p] p) (n : ℕ) :
    (toWC p x).coeff n = algebraMap (Ob p) (Cb p) (x.coeff n) :=
  WittVector.map_coeff _ x n
end GroundTheory.PAdicHodge.PhiGamma
