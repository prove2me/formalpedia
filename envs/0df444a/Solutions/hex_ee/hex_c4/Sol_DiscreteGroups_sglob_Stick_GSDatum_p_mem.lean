-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.p_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:43:57.156132+00:00
-- url     : https://prove2.me/submissions/3dc79fbb-69e9-4b46-a43a-af3ef5ed917a

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
include D
namespace DiscreteGroups.sglob.Stick.GSDatum
theorem _root_.solution : (p : A) ∈ Q.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← map_natCast D.ι,
    ← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_self, map_zero, map_zero]
end DiscreteGroups.sglob.Stick.GSDatum
