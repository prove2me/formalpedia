-- Prove2me | solution 1 for LateralTheory.E.longPfSes.long_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:16:43.837067+00:00
-- url     : https://prove2.me/submissions/d67a621c-d359-43f0-932f-f7fae8addcbe

import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
import Definitions.hex_3b.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_longPfSes
import Theorems.hex_3e.hex_48.Thm_LateralTheory_E_longPfSes_ses
import Theorems.hex_ae.hex_13.Thm_LateralTheory_E_longPf_long_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.longPfSes
open LateralTheory.E.CxDescPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.longPfSes
theorem _root_.solution (hLES : LateralTheory.E.longPf.LES) : LateralTheory.E.CxDescPf.long := LateralTheory.E.longPf.long_of hLES ses
end LateralTheory.E.longPfSes
