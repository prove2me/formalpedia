-- Prove2me | Theorems.hex_1a.hex_6c.Thm_UpperTheory_Gal_productCup_of_system_zEx_of
-- name    : UpperTheory.Gal.productCup_of_system.zEx_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:47:32.616257+00:00
-- url     : https://prove2.me/theorems/1a6c669a-9bf9-5557-9895-f3a2986e4a0d
-- title:
--   product Cup of system: z Ex of
-- statement:
--   The product Cup of system construction uses the z Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ImgTransInlE.lean#L32-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ImgTransInlE.lean#L32-L116

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_0c.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ImgTransInlE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.zEx_of :
    ZCol → ColZ → CechKoszulSystemCocycleGluing → KoszulBoundaryOfComponentMemIdeal → KSub → RS → ActsLin → SysOk → GoodZ → ThMuLat → ZEx := by sorry
