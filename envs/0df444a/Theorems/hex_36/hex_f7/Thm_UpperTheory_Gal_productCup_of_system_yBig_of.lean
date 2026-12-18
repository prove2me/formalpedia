-- Prove2me | Theorems.hex_36.hex_f7.Thm_UpperTheory_Gal_productCup_of_system_yBig_of
-- name    : UpperTheory.Gal.productCup_of_system.yBig_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:07:37.994326+00:00
-- url     : https://prove2.me/theorems/36f776a8-6c6e-55a6-ba60-7fcdff847669
-- title:
--   product Cup of system: y Big of
-- statement:
--   The product Cup of system construction uses the y Big of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/YbValTensor.lean#L113-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/YbValTensor.lean#L113-L307

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_13.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_YbValTensor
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

theorem UpperTheory.Gal.productCup_of_system.yBig_of :
    YCols → YKE → KoszulCocycleExistsWithPrescribedComponent → CechKoszulSystemCocycleGluing → SysOk → RS → PtT → LocMax → FixZ → GMap → DtBasic → ValBasic → RYBasic → OmLoc → YBig := by sorry
