-- Prove2me | Theorems.hex_07.hex_20.Thm_UpperTheory_Gal_KunnethLefschetz_offEx_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.offEx_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:45:28.463784+00:00
-- url     : https://prove2.me/theorems/072090ec-37c4-59ea-9e67-5fe849ecbf08
-- title:
--   Kunneth Lefschetz: off Ex holds
-- statement:
--   The Kunneth Lefschetz construction uses the off Ex holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/POffEx.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/POffEx.lean#L7-L19

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_6e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_POffEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum

theorem UpperTheory.Gal.KunnethLefschetz.offEx_holds :
    UpperTheory.Gal.KunnethLefschetz.OffEx := by sorry
