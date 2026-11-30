-- Prove2me | Theorems.hex_05.hex_0a.Thm_UpperTheory_V_Base_isBaseChange_iff_coordSum
-- name    : UpperTheory.V.Base.isBaseChange_iff_coordSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:40:44.681548+00:00
-- url     : https://prove2.me/theorems/050a231b-1404-4b64-9817-3ff99aee8990
-- title:
--   Base: is Base Change iff coord Sum
-- statement:
--   The Base construction uses the is Base Change iff coord Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/ContinuousCocycleMapApply.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/ContinuousCocycleMapApply.lean#L22-L32

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_0c.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContinuousCocycleMapApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Base
variable {R O ι N N' : Type} [CommRing R] [CommRing O] [Algebra R O] [Fintype ι] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module O N'] [Module R N'] [IsScalarTower R O N']

theorem UpperTheory.V.Base.isBaseChange_iff_coordSum (b : Module.Basis ι R O) (j : N →ₗ[R] N') :
    IsBaseChange O j ↔ Function.Bijective (coordSum b j) := by sorry
