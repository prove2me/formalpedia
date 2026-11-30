-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.addChar_apply_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:16:38.14781+00:00
-- url     : https://prove2.me/submissions/b513dd9d-9aba-4d15-8fb5-6e379760ee91

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution {g : ℕ} [Fact g.Prime] (ψ₀ : AddChar (ZMod g) Circle) (y : ZMod g) :
    ((ψ₀ y : Circle) : ℂ) = ((ψ₀ 1 : Circle) : ℂ) ^ y.val := by
  have h : y = y.val • (1 : ZMod g) := by rw [nsmul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [h, AddChar.map_nsmul_eq_pow]
  rw [Circle.coe_pow]
end DiscreteGroups.sglob.DzPin
