-- Prove2me | solution 2 for GlobalTheory.Formalism.L2.Col.HostOk.d_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:25.491466+00:00
-- url     : https://prove2.me/submissions/6a2055e8-01d9-4c79-bee8-26b5f2c9b3d5

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
import Definitions.hex_b8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.FrobeniusOrbits
open _root_.Formalism.L2.DIV
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open GlobalTheory.Formalism.L2.Col.HostOk
variable {R : Ranks} {H : _root_.Formalism.BasicNotions.Host R} (T : Frame H)
namespace GlobalTheory.Formalism.L2.Col.HostOk
theorem _root_.solution (H : _root_.Formalism.BasicNotions.Host R) : 0 < H.d := H.hyp.2.1.pos
end GlobalTheory.Formalism.L2.Col.HostOk
