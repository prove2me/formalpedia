-- Prove2me | Theorems.hex_16.hex_8e.Thm_UpperTheory_Gal_KunnethLefschetz_Di_untw_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.Di.untw_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:16:35.639538+00:00
-- url     : https://prove2.me/theorems/168e8b0c-638d-5fde-abea-7c4732a10f72
-- title:
--   Di: untw holds
-- statement:
--   The Di construction uses the untw holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/CupOneRight.lean#L86-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/CupOneRight.lean#L86-L107

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_0c.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_CupOneRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
open scoped TensorProduct
open UpperTheory.Gal.KunnethLefschetz.Di.PUntw

theorem UpperTheory.Gal.KunnethLefschetz.Di.untw_holds :
    UpperTheory.Gal.KunnethLefschetz.Di.Untw := by sorry
