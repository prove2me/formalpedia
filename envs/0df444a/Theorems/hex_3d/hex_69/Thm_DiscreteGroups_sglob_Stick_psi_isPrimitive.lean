-- Prove2me | Theorems.hex_3d.hex_69.Thm_DiscreteGroups_sglob_Stick_psi_isPrimitive
-- name    : DiscreteGroups.sglob.Stick.psi_isPrimitive
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:36:18.341776+00:00
-- url     : https://prove2.me/theorems/3d69ff66-8053-52d5-a7b3-40eb61215cd6
-- title:
--   Stick: psi is Primitive
-- statement:
--   The Stick construction uses the psi is Primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L27-L34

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

theorem DiscreteGroups.sglob.Stick.psi_isPrimitive (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [Algebra (ZMod p) k]
    {A : Type*} [CommRing A] [IsDomain A] (ζ : A) (hζ : IsPrimitiveRoot ζ p) :
    (psi p k ζ hζ.pow_eq_one).IsPrimitive := by sorry
