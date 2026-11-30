-- Prove2me | solution 1 for GlobalTheory.OrbFinAf.CompactOrbitVectors.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:01.832079+00:00
-- url     : https://prove2.me/submissions/4a3725c6-0a48-48dc-bbde-29dbf5b6943a

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_5e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.CompactOrbitVectors
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
namespace GlobalTheory.OrbFinAf.CompactOrbitVectors
theorem _root_.solution (v : AwayP p) : Continuous (AfP.eval (p := p) v) :=
  RestrictedProduct.continuous_eval v
end GlobalTheory.OrbFinAf.CompactOrbitVectors
