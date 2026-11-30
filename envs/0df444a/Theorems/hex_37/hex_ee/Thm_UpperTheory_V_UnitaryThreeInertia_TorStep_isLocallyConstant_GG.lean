-- Prove2me | Theorems.hex_37.hex_ee.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_isLocallyConstant_GG
-- name    : UpperTheory.V.UnitaryThreeInertia.TorStep.isLocallyConstant_GG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:12:07.69337+00:00
-- url     : https://prove2.me/theorems/37ee9e1a-c2aa-5ee6-a3f3-0a042f9ee0d8
-- title:
--   Tor Step: is Locally Constant GG
-- statement:
--   The Tor Step construction uses the is Locally Constant GG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L188-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L188-L198

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep

theorem UpperTheory.V.UnitaryThreeInertia.TorStep.isLocallyConstant_GG {A D : Type} [CommRing A] [Group D] [TopologicalSpace D] (η : D →* ℤˣ)
    (hη : IsLocallyConstant η) (r : D →* GG 3 A) (hr : HasMult η r) (h : IsLocallyConstant (mats r)) :
    IsLocallyConstant r := by sorry
