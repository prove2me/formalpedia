-- Prove2me | Theorems.hex_33.hex_f1.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_red_of_map
-- name    : UpperTheory.V.UnitaryThreeInertia.Obs.red_of_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:28:44.971135+00:00
-- url     : https://prove2.me/theorems/33f17f30-18d1-5041-a846-d02ae222fb77
-- title:
--   Obs: red of map
-- statement:
--   The Obs construction uses the red of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsSetLift.lean#L307-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsSetLift.lean#L307-L319

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
variable {ε : N →ₗ[O] R}
variable {O R R' : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [CommRing R'] [IsLocalRing R']
  [Algebra O R']

theorem UpperTheory.V.UnitaryThreeInertia.Obs.red_of_map {D : Type} [Group D] (p : R →ₐ[O] R') (η : D →* ℤˣ) (Ψ : D →* Oˣ) (g : D) (x : GG 3 R)
    (hx : EntIn (maximalIdeal R') ((GG.map (p : R →+* R') x).mat - ((r0 η Ψ g).mat).map (algebraMap O R'))) :
    EntIn (maximalIdeal R) (x.mat - ((r0 η Ψ g).mat).map (algebraMap O R)) := by sorry
