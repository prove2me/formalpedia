-- Prove2me | Theorems.hex_13.hex_5c.Thm_Formalism_MainNotions_G_Joints_SzII_arith
-- name    : Formalism.MainNotions.G.Joints.SzII_arith
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:36.530841+00:00
-- url     : https://prove2.me/theorems/135cafdc-ff1c-5780-ba4b-f171c1610faf
-- title:
--   Joints: Sz II arith
-- statement:
--   The Joints construction uses the Sz II arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L56-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L56-L109

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.SzII_arith (x sz k r N n' Q5 DIIc c c0 XA E2 b' R : ℝ) (hx : 500 ≤ x) (hsz0 : 0 ≤ sz) (hk0 : 0 ≤ k)
    (hr0 : 0 ≤ r) (hN0 : 0 ≤ N) (hn0 : 0 ≤ n') (hQ0 : 0 ≤ Q5) (hD0 : 0 ≤ DIIc) (hc0 : 0 ≤ c) (hc00 : 0 ≤ c0)
    (hsz : sz ≤ x) (hk : k ≤ x ^ 6) (hr : r ≤ x) (hN : N ≤ x ^ 3) (hn : n' ≤ x ^ 3) (hQ : Q5 ≤ E2)
    (hD : DIIc ≤ x ^ 18 * b') (hc : c ≤ b') (hc0' : c0 ≤ 5 * b') (hb : 1 ≤ b') (hXA : XA = x ^ 26)
    (hR : x ^ 69 * (E2 * b') ≤ R) :
    sz * k ^ 3 * r ^ 2 * N * Q5 * (8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c)) * XA ≤ R := by sorry
