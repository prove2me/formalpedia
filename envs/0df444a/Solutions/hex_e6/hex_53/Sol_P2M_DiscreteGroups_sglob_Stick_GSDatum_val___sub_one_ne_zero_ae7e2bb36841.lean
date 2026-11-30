-- Prove2me | solution 1 for P2M_DiscreteGroups_sglob_Stick_GSDatum_val___sub_one_ne_zero_ae7e2bb36841
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:42:17.8794+00:00
-- url     : https://prove2.me/submissions/ae518ca8-3fe0-4bf8-a1d2-2eda00eb2a26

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
namespace DiscreteGroups.sglob.Stick.GSDatum
theorem _root_.solution : Q.intValuation (D.ζ - 1) ≠ 0 := by
  have hp : p.Prime := Fact.out
  exact Q.intValuation_ne_zero _ (sub_ne_zero.2 (D.prim.ne_one hp.one_lt))
end DiscreteGroups.sglob.Stick.GSDatum
