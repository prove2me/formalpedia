-- Prove2me | Theorems.hex_12.hex_a3.Thm_UpperTheory_Gal_productCup_of_system_yCmpG_of
-- name    : UpperTheory.Gal.productCup_of_system.yCmpG_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:08:30.445141+00:00
-- url     : https://prove2.me/theorems/12a3cf61-bcf8-5bd8-a503-a62bcf387c9d
-- title:
--   product Cup of system: y Cmp G of
-- statement:
--   The product Cup of system construction uses the y Cmp G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PYCmpG.lean#L321-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PYCmpG.lean#L321-L366

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_91.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYCmpG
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
set_option autoImplicit false

theorem UpperTheory.Gal.productCup_of_system.yCmpG_of :
    YCols → YKE → PtG → FixLoc → K1 → KoszulBoundaryOfComponentMemIdeal → K3 → LocReg → LocMax → LocForms → CechKoszulSystemBoundaryCriterion → SysBasic → SysOk → RS → ValBasic → RYBasic → OmLoc → WdUni → YCmpG := by sorry
