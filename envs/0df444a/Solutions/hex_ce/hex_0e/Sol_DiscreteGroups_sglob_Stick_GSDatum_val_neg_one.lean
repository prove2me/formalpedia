-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.val_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:27.17932+00:00
-- url     : https://prove2.me/submissions/b473704b-b393-431c-9758-6e76a9dc3092

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub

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
theorem _root_.solution (χ : MulChar k A) : Q.intValuation (χ (-1)) = 1 := by
  have h : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  have h1 : Q.intValuation (χ (-1)) * Q.intValuation (χ (-1)) = 1 := by
    rw [← map_mul, h, map_one]
  refine le_antisymm (Q.intValuation_le_one _) ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Q.intValuation (χ (-1)) * Q.intValuation (χ (-1)) := h1.symm
    _ ≤ Q.intValuation (χ (-1)) := mul_le_of_le_one_right' (Q.intValuation_le_one _)
end DiscreteGroups.sglob.Stick.GSDatum
