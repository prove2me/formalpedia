-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.val_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:56:55.361507+00:00
-- url     : https://prove2.me/submissions/27b8d1b4-0179-4e14-9bcf-f0f5f73b0d9b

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
theorem _root_.solution {χ₁ χ₂ : MulChar k A} (h : χ₁ * χ₂ ≠ 1) :
    Q.intValuation (gaussSum χ₁ D.ψ) * Q.intValuation (gaussSum χ₂ D.ψ) ≤
      Q.intValuation (gaussSum (χ₁ * χ₂) D.ψ) := by
  rw [← map_mul, ← jacobiSum_mul_nontrivial h D.ψ, map_mul]
  exact mul_le_of_le_one_right' (Q.intValuation_le_one _)
end DiscreteGroups.sglob.Stick.GSDatum
