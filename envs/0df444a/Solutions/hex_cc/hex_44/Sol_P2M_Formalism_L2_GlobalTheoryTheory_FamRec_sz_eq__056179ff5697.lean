-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_FamRec_sz_eq__056179ff5697
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:47:51.626839+00:00
-- url     : https://prove2.me/submissions/e925cd1e-da3e-4281-a71d-388d0e0acde4

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (w : D.what₂.places.Pl) (y : ℝ) :
    SizeData₂.sz w y = 2 * (SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * y) := by
  unfold SizeData₂.sz; ring
end Formalism.L2.GlobalTheoryTheory.FamRec
