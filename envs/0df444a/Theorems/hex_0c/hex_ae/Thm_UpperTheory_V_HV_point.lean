-- Prove2me | Theorems.hex_0c.hex_ae.Thm_UpperTheory_V_HV_point
-- name    : UpperTheory.V.HV.point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:44:42.061327+00:00
-- url     : https://prove2.me/theorems/0cae047f-d921-56c5-9ade-b77db32fa3af
-- title:
--   HV: point
-- statement:
--   The HV construction uses the point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PointArith.lean#L36-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PointArith.lean#L36-L92

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_f9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PointArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.point :
    SumIn → SumOut → PointHV := by sorry
